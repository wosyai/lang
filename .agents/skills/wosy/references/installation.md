# Installation

No release installer is published yet. Once the assets and these scripts are on `main`, download the installer from GitHub and run it locally. The script verifies the archive's SHA-256 before replacing a binary. It installs only Wosy, without admin access or shell profile edits.

Linux x64 or macOS arm64:

```sh
curl -fsSLo install.sh https://raw.githubusercontent.com/wosyai/lang/main/install.sh
sh install.sh
```

Default: `~/.local/bin/wosy`. Add `$HOME/.local/bin` to `PATH` if `wosy` is not found.

Windows x64 (PowerShell):

```powershell
Invoke-WebRequest -UseBasicParsing https://raw.githubusercontent.com/wosyai/lang/main/install.ps1 -OutFile install.ps1
.\install.ps1
```

Default: `%LOCALAPPDATA%\Wosy\bin\wosy.exe`. Add that `bin` directory to your user `PATH` if needed. Pass a release tag as `sh install.sh vX.Y.Z` or `.\install.ps1 -Version vX.Y.Z` to pin the download.

If the Windows executable reports a missing MSVC runtime DLL, install the [Microsoft Visual C++ v14 Redistributable for x64](https://learn.microsoft.com/en-us/cpp/windows/latest-supported-vc-redist/). The Wosy installer does not install the runtime.

## Additional tools

| Task | Install only if needed |
| --- | --- |
| Parse without Git dependencies | No compiler toolchain beyond Wosy and its host runtime |
| Fetch or sync Git dependencies | Git on `PATH` only if using Git dependencies; see [Git dependencies by host](cli.md#git-dependencies-by-host) |
| Build native programs | Clang, system linker and development SDK |
| Build WASM | Clang and `wasm-ld` |
| Run WASI locally | Wasmtime |
| Build Wosy itself from source | Rust and LLVM 18.1 development libraries |

On Ubuntu 24.04, install native tools with `sudo apt install clang build-essential`; add `git` or `lld` only if needed. On macOS, use `xcode-select --install` for Clang, the linker, and SDK. On Windows, use LLVM Clang and Visual Studio C++ Build Tools with a Windows SDK.

The earlier Windows x64 and macOS arm64 parity candidates passed offline installation and a native smoke test (`init`, `build`, and `run`). Their generated scripts use PowerShell and `sh`, respectively, without Python. That evidence does not qualify WASM or the Dev2 port on either host, and no release was published.

## Release assets

Create releases manually from a release tag on `main`, using the platform binaries that were already tested. Keep the release as a draft until all assets are uploaded. Do not trigger validations from the release.

- `wosy-linux-x64.tar.gz` and `wosy-macos-arm64.tar.gz`: one top-level file, `wosy`.
- `wosy-windows-x64.zip`: one top-level file, `wosy.exe`.
- Upload `<archive>.sha256` alongside each archive. Write only the 64-digit SHA-256 digest, followed by a newline.

With the release tag and all six assets ready, run `gh release create <tag> <assets...> --draft --verify-tag`. Publish the draft only after verifying the asset names and hashes.
