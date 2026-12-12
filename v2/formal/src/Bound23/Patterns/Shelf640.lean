import Bound23.Data

namespace L128.Bound23.Bank
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false
def field640 : Field := ⟨6,21079968981024,24,96,⟨5,0x170001600015000140000000000000009ca307b9ac5a928398a418820⟩,⟨8,0xc0c0c0c00000000000c0c0c000c0c0c0000000c0000000b4⟩,.one⟩
theorem good640 : field640.Valid := ⟨by decide +kernel,trivial⟩
def field641 : Field := ⟨6,15454100795392,22,96,⟨5,0x2b400000000000000000272000000000000000002307b9ac5a928398a418820⟩,⟨8,0xc0c0c01dc0c0c000c000c000c000c000c000c000c000⟩,.one⟩
theorem good641 : field641.Valid := ⟨by decide +kernel,trivial⟩
def field642 : Field := ⟨6,15454117572616,18,96,⟨5,0x230000000000000000001ee000000000000000001ac02c0a02408398a418820⟩,⟨8,0xc0c0c0c0c0ba000000000000c000c000c097⟩,.one⟩
theorem good642 : field642.Valid := ⟨by decide +kernel,trivial⟩
def field643 : Field := ⟨6,33123326763008,34,96,⟨6,0x8607de75c6da6585d65544d24503ce34c2ca2481c61440c2040⟩,⟨8,0xc0c000000000000000000000000000000063000000000000006300000062006300c0⟩,.one⟩
theorem good643 : field643.Valid := ⟨by decide +kernel,trivial⟩
def field644 : Field := ⟨6,29842038333472,22,96,⟨5,0x1500014000009ca30000007b9ac000005a928398a418820⟩,⟨8,0xc0c0000000000000009b0000000000c0c0c0000000c0⟩,.one⟩
theorem good644 : field644.Valid := ⟨by decide +kernel,trivial⟩
def field645 : Field := ⟨6,16553612423200,20,96,⟨5,0x1300000000000000000012000000000000000002307b9ac5a928398a418820⟩,⟨8,0xc0c000c000000097000000ac000000ac000000c0⟩,.one⟩
theorem good645 : field645.Valid := ⟨by decide +kernel,trivial⟩
def field646 : Field := ⟨6,34222838390816,33,96,⟨6,0x207de75c6da6585d65544d24503ce34c2ca2481c61440c2040⟩,⟨8,0xc000000000000000000000000000000088000000000000008900000088008888c0⟩,.one⟩
theorem good646 : field646.Valid := ⟨by decide +kernel,trivial⟩
def field647 : Field := ⟨6,30932893437952,28,96,⟨5,0xdeb38002f6002b400272002307b9ac5a928398a418820⟩,⟨8,0xc0c0c0c00000000000000000000000006cc000006cc00000c0c009c0⟩,.one⟩
theorem good647 : field647.Valid := ⟨by decide +kernel,trivial⟩
def field648 : Field := ⟨6,6640357617664,22,96,⟨5,0x2b4000000027200000002300000000000001ee001ac000005a928398a418820⟩,⟨8,0xc0c0c000c0c0c0c0c0a100000000c000c0c00000c000⟩,.one⟩
theorem good648 : field648.Valid := ⟨by decide +kernel,trivial⟩
def shelf640 : Library := (join 644 (join 642 (join 641 (fun _ => field640) (fun _ => field641)) (join 643 (fun _ => field642) (fun _ => field643))) (join 646 (join 645 (fun _ => field644) (fun _ => field645)) (join 647 (fun _ => field646) (join 648 (fun _ => field647) (fun _ => field648)))))
theorem shelf640_ok : Good shelf640 := (node 644 (node 642 (node 641 (leaf good640) (leaf good641)) (node 643 (leaf good642) (leaf good643))) (node 646 (node 645 (leaf good644) (leaf good645)) (node 647 (leaf good646) (node 648 (leaf good647) (leaf good648)))))
end L128.Bound23.Bank
#print axioms L128.Bound23.Bank.shelf640_ok
