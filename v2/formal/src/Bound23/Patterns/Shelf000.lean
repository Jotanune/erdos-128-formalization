import Bound23.Data

namespace L128.Bound23.Bank
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false
def field0 : Field := ⟨4,0,16,48,⟨4,0xfedcba9876543210⟩,⟨7,0x14db0002e60⟩,.square ⟨20,0xf60ffa5e740000000000a581e3d345f6100a5e730000000000a581d3d3460000000000⟩⟩
theorem good0 : field0.Valid := ⟨by decide +kernel,trivial⟩
def field1 : Field := ⟨4,16909320,9,48,⟨4,0x8070600543210⟩,⟨7,0x60c180000c180000⟩,.square ⟨21,0x77d8c00000065da00000142cc03bec5865d9e8597e00000⟩⟩
theorem good1 : field1.Valid := ⟨by decide +kernel,trivial⟩
def field2 : Field := ⟨4,50531340,7,48,⟨3,0x6005004688⟩,⟨7,0x183060000004e⟩,.square ⟨21,0x56511ab288a00000⟩⟩
theorem good2 : field2.Valid := ⟨by decide +kernel,trivial⟩
def field3 : Field := ⟨4,67633152,12,48,⟨4,0xba9876543210⟩,⟨7,0x1830600000060⟩,.square ⟨21,0x3b78221819d0c0ce1d0157eb2e90422882115185a92f13e977eb0bbf586287c⟩⟩
theorem good3 : field3.Valid := ⟨by decide +kernel,trivial⟩
def field4 : Field := ⟨4,84542472,8,48,⟨3,0x1c602c688⟩,⟨7,0xc1800000180060⟩,.square ⟨21,0x8692c9c25fc5a09aa60b32fa7da872e09ecd31e98a⟩⟩
theorem good4 : field4.Valid := ⟨by decide +kernel,trivial⟩
def field5 : Field := ⟨4,101189632,10,48,⟨4,0x9876543210⟩,⟨7,0x306000000000000060⟩,.square ⟨21,0x770418f382c58909151668e46862989a391a18a604c3601d709⟩⟩
theorem good5 : field5.Valid := ⟨by decide +kernel,trivial⟩
def field6 : Field := ⟨4,117966856,9,48,⟨4,0x876543210⟩,⟨7,0x6000000000000060⟩,.square ⟨20,0xc73c34c218a18fda18fdba40ea18fdba40eba40e66b6a⟩⟩
theorem good6 : field6.Valid := ⟨by decide +kernel,trivial⟩
def field7 : Field := ⟨4,0,16,48,⟨4,0xfedcba9876543210⟩,⟨7,0x25000005e000005e0000060⟩,.square ⟨20,0xf4234f42330000000000a611fa61200000000000a611fa6120000000000042b0842b0700000⟩⟩
theorem good7 : field7.Valid := ⟨by decide +kernel,trivial⟩
def field8 : Field := ⟨4,16909320,9,48,⟨4,0x8070600543210⟩,⟨7,0x60c180000c180000⟩,.square ⟨21,0x9a2620000002f1b40000134b8a4d13082f1ba6971200000⟩⟩
theorem good8 : field8.Valid := ⟨by decide +kernel,trivial⟩
def field9 : Field := ⟨4,50531340,7,48,⟨3,0x6005004688⟩,⟨7,0x1830600000049⟩,.square ⟨21,0x565116b288c00000⟩⟩
theorem good9 : field9.Valid := ⟨by decide +kernel,trivial⟩
def field10 : Field := ⟨4,67633152,12,48,⟨4,0xba9876543210⟩,⟨7,0x1830600000060⟩,.square ⟨20,0x7a03e9ec979ec971232ffa5fb4418e4418ef438b87f8150da850da862012⟩⟩
theorem good10 : field10.Valid := ⟨by decide +kernel,trivial⟩
def field11 : Field := ⟨4,84542472,8,48,⟨3,0x1c602c688⟩,⟨7,0xc1800000180060⟩,.square ⟨21,0x83e0e945e5c861deac5e323cada2b1e101ff726ec6⟩⟩
theorem good11 : field11.Valid := ⟨by decide +kernel,trivial⟩
def field12 : Field := ⟨4,101189632,10,48,⟨4,0x9876543210⟩,⟨7,0x306000000000000060⟩,.square ⟨21,0x1587a15801308f689472a66e98845bf99ba62116fc558a2213e0⟩⟩
theorem good12 : field12.Valid := ⟨by decide +kernel,trivial⟩
def field13 : Field := ⟨4,117966856,9,48,⟨4,0x876543210⟩,⟨7,0x6000000000000060⟩,.square ⟨20,0xc6f8121c52a06b7a06b7b96b4a06b7b96b4b96b483b34⟩⟩
theorem good13 : field13.Valid := ⟨by decide +kernel,trivial⟩
def field14 : Field := ⟨4,0,16,48,⟨4,0xfedcba9876543210⟩,⟨7,0x120003060⟩,.square ⟨20,0xc772682747869b85fb955ac8864fd189e9a34671869b85fb9598e641283989e9a34671bf0f645b57⟩⟩
theorem good14 : field14.Valid := ⟨by decide +kernel,trivial⟩
def field15 : Field := ⟨4,16909320,9,48,⟨4,0x8070600543210⟩,⟨7,0x6001800600000060⟩,.square ⟨21,0x6ebab4a03a9a4e85280ea693a19e8959500a8a8054d5644⟩⟩
theorem good15 : field15.Valid := ⟨by decide +kernel,trivial⟩
def field16 : Field := ⟨4,50531340,7,48,⟨3,0x6005004688⟩,⟨7,0x1830600000047⟩,.square ⟨21,0x56511ab288a00000⟩⟩
theorem good16 : field16.Valid := ⟨by decide +kernel,trivial⟩
def field17 : Field := ⟨4,67633152,12,48,⟨4,0xba9876543210⟩,⟨7,0x306000000000003060⟩,.square ⟨20,0xb2a3bbe2929f66145378a8361a90208737b3bdb4401651f5aee7d1332e7e⟩⟩
theorem good17 : field17.Valid := ⟨by decide +kernel,trivial⟩
def field18 : Field := ⟨4,84542472,8,48,⟨3,0x1c602c688⟩,⟨7,0x30600003060⟩,.square ⟨21,0x1ed0f1dcfd9c4d346463276a0a02e3e97e58301141⟩⟩
theorem good18 : field18.Valid := ⟨by decide +kernel,trivial⟩
def field19 : Field := ⟨4,101189632,10,48,⟨4,0x9876543210⟩,⟨7,0x306000000000000060⟩,.square ⟨20,0xad410b7c699c0805943bc590860545c590860545d59ae080e7⟩⟩
theorem good19 : field19.Valid := ⟨by decide +kernel,trivial⟩
def field20 : Field := ⟨4,117966856,9,48,⟨4,0x876543210⟩,⟨7,0x6000000000000060⟩,.square ⟨20,0xed9d73fbf8829d1829d1c0112829d1c0112c01127eab0⟩⟩
theorem good20 : field20.Valid := ⟨by decide +kernel,trivial⟩
def field21 : Field := ⟨4,0,16,48,⟨4,0xfedcba9876543210⟩,⟨7,0x46000005b000005b0000060⟩,.square ⟨20,0xe9358e93570000000000b3db5b3db60000000000b3db5b3db600000000000b3900b38f00000⟩⟩
theorem good21 : field21.Valid := ⟨by decide +kernel,trivial⟩
def field22 : Field := ⟨4,16909320,9,48,⟨4,0x8070600543210⟩,⟨7,0x600003060c003000⟩,.square ⟨21,0x3272b4ede00ec25b463be56819193958ec258ad032682c0⟩⟩
theorem good22 : field22.Valid := ⟨by decide +kernel,trivial⟩
def field23 : Field := ⟨4,50531340,7,48,⟨3,0x6005004688⟩,⟨7,0x182ce00000038⟩,.square ⟨21,0x5e078ca29ee5df272e34f20bc9105e48c4ad6⟩⟩
theorem good23 : field23.Valid := ⟨by decide +kernel,trivial⟩
def field24 : Field := ⟨4,67633152,12,48,⟨4,0xba9876543210⟩,⟨7,0x1830600000060⟩,.square ⟨21,0x5e6e68d28dc6946e330d914bc209b1f84d8fda6abe2513e8b59fc5acfe27ff3⟩⟩
theorem good24 : field24.Valid := ⟨by decide +kernel,trivial⟩
def field25 : Field := ⟨4,84542472,8,48,⟨3,0x1c602c688⟩,⟨7,0xc180000c180000⟩,.square ⟨21,0x9a703b7dfcca48688204807cd1a635ad0e320a5f0c⟩⟩
theorem good25 : field25.Valid := ⟨by decide +kernel,trivial⟩
def field26 : Field := ⟨4,101189632,10,48,⟨4,0x9876543210⟩,⟨7,0x3060c003000c003000⟩,.square ⟨21,0x2aaf20a6a52402228a10a4cd4c490f3f33531243cfc1d4a47084b⟩⟩
theorem good26 : field26.Valid := ⟨by decide +kernel,trivial⟩
def field27 : Field := ⟨4,117966856,9,48,⟨4,0x876543210⟩,⟨7,0x6000000020000060⟩,.square ⟨21,0x151e4c3d86594856ca42b697c2f2a43ea501f5280fa930eb⟩⟩
theorem good27 : field27.Valid := ⟨by decide +kernel,trivial⟩
def field28 : Field := ⟨4,0,16,48,⟨4,0xfedcba9876543210⟩,⟨7,0x8d72e60⟩,.square ⟨20,0xe58bcb62d3b62d30be18e58bbb62d4b62d40be1700000000000000000000⟩⟩
theorem good28 : field28.Valid := ⟨by decide +kernel,trivial⟩
def field29 : Field := ⟨4,16909320,9,48,⟨4,0x8070600543210⟩,⟨7,0xc003000c183000⟩,.square ⟨21,0x9bf2916c1d0e186c5b0743861bd28b6163218b190c668db⟩⟩
theorem good29 : field29.Valid := ⟨by decide +kernel,trivial⟩
def field30 : Field := ⟨4,50531340,7,48,⟨3,0x6005004688⟩,⟨7,0x1830410048031⟩,.square ⟨21,0x5e011ccfc7639f83276fd25dfd0efc78c6514⟩⟩
theorem good30 : field30.Valid := ⟨by decide +kernel,trivial⟩
def field31 : Field := ⟨4,67633152,12,48,⟨4,0xba9876543210⟩,⟨7,0x1830600000060⟩,.square ⟨21,0x500fe9150548a82a2d22d0c07b0dd7906ebc9ad63e1f2268b199c58cce2f5bb⟩⟩
theorem good31 : field31.Valid := ⟨by decide +kernel,trivial⟩
def field32 : Field := ⟨4,84542472,8,48,⟨3,0x1c602c688⟩,⟨7,0xc180000c180000⟩,.square ⟨21,0x9c2eb3826a8a7fde8453d02f84260968fa71aa4391⟩⟩
theorem good32 : field32.Valid := ⟨by decide +kernel,trivial⟩
def field33 : Field := ⟨4,101189632,10,48,⟨4,0x9876543210⟩,⟨7,0x3060c003000c003000⟩,.square ⟨21,0x2a7c80af1f0453718ac0c4b831890de32e0c624378c1f8106dab1⟩⟩
theorem good33 : field33.Valid := ⟨by decide +kernel,trivial⟩
def field34 : Field := ⟨4,117966856,9,48,⟨4,0x876543210⟩,⟨7,0x6000000000018060⟩,.square ⟨21,0x153ea23842c94328cb09128f9af28651a69ecd1f35e9bbfb⟩⟩
theorem good34 : field34.Valid := ⟨by decide +kernel,trivial⟩
def field35 : Field := ⟨4,0,16,48,⟨4,0xfedcba9876543210⟩,⟨7,0x1368e0⟩,.square ⟨21,0x92cea9b1984db9b244eac27211902ed065e143d81927211902ed065e143d8194cf61a374a520eea9ff8a⟩⟩
theorem good35 : field35.Valid := ⟨by decide +kernel,trivial⟩
def field36 : Field := ⟨4,16909320,9,48,⟨4,0x8070600543210⟩,⟨7,0x6001800600000060⟩,.square ⟨21,0x2de2b10cb9cece04432e73b3811fe8e194040ca020682e0⟩⟩
theorem good36 : field36.Valid := ⟨by decide +kernel,trivial⟩
def field37 : Field := ⟨4,50531340,7,48,⟨3,0x6005004688⟩,⟨7,0xc183039⟩,.square ⟨21,0x1c7e94e90d67486bbc2cd190df0c86f8bf2a5⟩⟩
theorem good37 : field37.Valid := ⟨by decide +kernel,trivial⟩
def field38 : Field := ⟨4,67633152,12,48,⟨4,0xba9876543210⟩,⟨7,0x1830600000060⟩,.square ⟨21,0x291f08f09ec784f63507231b54134f4c9a7a78f38a275d420b1fd058fe02a9d⟩⟩
theorem good38 : field38.Valid := ⟨by decide +kernel,trivial⟩
def field39 : Field := ⟨4,84542472,8,48,⟨3,0x1c602c688⟩,⟨7,0xc1800000180060⟩,.square ⟨21,0x955863b5559233f62b7d43e1fe1f96dc4fc6abfc9d⟩⟩
theorem good39 : field39.Valid := ⟨by decide +kernel,trivial⟩
def shelf000 : Library := (join 20 (join 10 (join 5 (join 2 (join 1 (fun _ => field0) (fun _ => field1)) (join 3 (fun _ => field2) (join 4 (fun _ => field3) (fun _ => field4)))) (join 7 (join 6 (fun _ => field5) (fun _ => field6)) (join 8 (fun _ => field7) (join 9 (fun _ => field8) (fun _ => field9))))) (join 15 (join 12 (join 11 (fun _ => field10) (fun _ => field11)) (join 13 (fun _ => field12) (join 14 (fun _ => field13) (fun _ => field14)))) (join 17 (join 16 (fun _ => field15) (fun _ => field16)) (join 18 (fun _ => field17) (join 19 (fun _ => field18) (fun _ => field19)))))) (join 30 (join 25 (join 22 (join 21 (fun _ => field20) (fun _ => field21)) (join 23 (fun _ => field22) (join 24 (fun _ => field23) (fun _ => field24)))) (join 27 (join 26 (fun _ => field25) (fun _ => field26)) (join 28 (fun _ => field27) (join 29 (fun _ => field28) (fun _ => field29))))) (join 35 (join 32 (join 31 (fun _ => field30) (fun _ => field31)) (join 33 (fun _ => field32) (join 34 (fun _ => field33) (fun _ => field34)))) (join 37 (join 36 (fun _ => field35) (fun _ => field36)) (join 38 (fun _ => field37) (join 39 (fun _ => field38) (fun _ => field39)))))))
theorem shelf000_ok : Good shelf000 := (node 20 (node 10 (node 5 (node 2 (node 1 (leaf good0) (leaf good1)) (node 3 (leaf good2) (node 4 (leaf good3) (leaf good4)))) (node 7 (node 6 (leaf good5) (leaf good6)) (node 8 (leaf good7) (node 9 (leaf good8) (leaf good9))))) (node 15 (node 12 (node 11 (leaf good10) (leaf good11)) (node 13 (leaf good12) (node 14 (leaf good13) (leaf good14)))) (node 17 (node 16 (leaf good15) (leaf good16)) (node 18 (leaf good17) (node 19 (leaf good18) (leaf good19)))))) (node 30 (node 25 (node 22 (node 21 (leaf good20) (leaf good21)) (node 23 (leaf good22) (node 24 (leaf good23) (leaf good24)))) (node 27 (node 26 (leaf good25) (leaf good26)) (node 28 (leaf good27) (node 29 (leaf good28) (leaf good29))))) (node 35 (node 32 (node 31 (leaf good30) (leaf good31)) (node 33 (leaf good32) (node 34 (leaf good33) (leaf good34)))) (node 37 (node 36 (leaf good35) (leaf good36)) (node 38 (leaf good37) (node 39 (leaf good38) (leaf good39)))))))
end L128.Bound23.Bank
#print axioms L128.Bound23.Bank.shelf000_ok
