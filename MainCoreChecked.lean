import MainCore
import CoreBounded

namespace AzizMackenzie.MainSchedule
open Target Physical MeasuredExits ExtractionMarks SubCoreMachine

noncomputable def protocolCore {n} (two : 2 ≤ n) : Core n ((n^2)^(n+1)) where
  ask i xs next := boundedCore n two i xs (fun _ => .done (fun _ => [])) (fun r => next (extractAnswer r))

theorem protocolCore_ok {n} (v : Profile n) (two : 2 ≤ n) : Honest v (protocolCore two) := by
  intro b i xs ht next post
  apply boundedCore_ok v two i xs ht.valid ht.ordered
  intro a cert
  apply post
  apply local_of_partition v two i xs ht (extractAnswer a)
  · exact fun j => ⟨cert.distribution.valid j, cert.distribution.ordered j⟩
  · exact ⟨cert.distribution.wasteValid,cert.distribution.wasteOrdered⟩
  · exact cert.distribution.cover
  · exact cert.distribution.separate
  · exact cert.distribution.wasteSeparate
  · exact cert.envy
  · obtain ⟨_,_,_,j,_,_,ne,_,_,own,other⟩ := cert.complete
    exact ⟨j,ne,own,other⟩

end AzizMackenzie.MainSchedule