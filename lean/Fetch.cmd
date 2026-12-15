@echo off
setlocal EnableExtensions DisableDelayedExpansion
cd /d "%~dp0" || exit /b 1
if not exist Vendor mkdir Vendor
if not exist Vendor\downloads mkdir Vendor\downloads
if not exist Vendor\src\Statements\SharpMordellConjectureProved.lean (
call :part 2 a21c642f909036f3fac05939bd00107906876ef12da9418b71fd67f7151eebbf || exit /b 1
call :part 3 4ce776c7c7aa7874e4425d5743c053ffdbe333d9acdfe96e3aad317213ca82ac || exit /b 1
call :part 4 2643141a539f1c9f9d21b97081d998a94dd85813c9edccdcc083c35690f131ef || exit /b 1
)
call :verify Vendor\src\Statements\SharpMordellConjecture.lean fb46547c0feb477da20dc6f3e7130ff5fd97525263c4d26e9cc1f4b5db7558ab || exit /b 1
call :verify Vendor\src\Statements\SharpMordellConjectureProved.lean 1ef0a78578f8098954fc9dfc90c5b12b5ca11a178976b08cfc5177f954149ca2 || exit /b 1
call :verify Vendor\lake-manifest.json 3a85cbfe5f33b1764fede9c70ec50fd059ac70347ab35b73bdc76ccf4629d5db || exit /b 1
echo Sharp Mordell sources staged. No proof replay yet.
exit /b 0
:part
set "F=Arithmetic_part%1of14.tar.gz"
echo Downloading %F%
if not exist "Vendor\downloads\%F%" (
curl.exe --fail --show-error --location --retry 2 --proto "=https" --proto-redir "=https" -o "Vendor\downloads\%F%.part" "https://math.mit.edu/~drew/alpoge-anon-claude/source/%F%" || exit /b 1
call :verify "Vendor\downloads\%F%.part" %2 || exit /b 1
move /y "Vendor\downloads\%F%.part" "Vendor\downloads\%F%" >nul || exit /b 1
)
call :verify "Vendor\downloads\%F%" %2 || exit /b 1
tar.exe -xf "Vendor\downloads\%F%" -C Vendor --strip-components 2 "Arithmetic/project-02/*" || exit /b 1
exit /b 0
:verify
certutil.exe -hashfile "%~1" SHA256 | findstr.exe /i /x "%~2" >nul
if errorlevel 1 (
echo Integrity check failed for %~1
exit /b 1
)
exit /b 0
