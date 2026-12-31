module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.slice_data_with_extra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.square_of_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.transport_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.square_with_extra

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Choose a square carrying the given extra data, together with a universal
square on the new moduli stack obtained by inverse postcomposition. -/
theorem stableMapUniversalSquareWith_targetIso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβback : β = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map
        (Over.homMk e.symm.hom (schemeIso_inv_comp_structureMap e he) :
          Y'.over ⟶ Y.over)) β')
    (P : ∀ {D E : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X D →
      StackInGroupoids.Hom E D → Prop)
    (hP : stableMapUniversalSquareWith Y n β (some P)) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y' n β'
    let l := markedMapPostcompDegreeSlice Y' Y e.symm
      (schemeIso_inv_comp_structureMap e he) n β' β hβback
    let g : StackInGroupoids.Hom (stableMapDMRealization Y' n β').X
      (stableMapDMRealization Y n β).X := sliceExtensionMap l
    ∃ (B C : StackInGroupoids.{0}) (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B), P p q ∧
        (∀ Q : ∀ {D E : StackInGroupoids.{0}}, StackInGroupoids.Hom
            (stableMapDMRealization Y n β).X D → StackInGroupoids.Hom E D → Prop,
          Q p q → stableMapUniversalSquareWith Y n β (some Q)) ∧
        ∀ Q : ∀ {D E : StackInGroupoids.{0}}, StackInGroupoids.Hom
            (stableMapDMRealization Y' n β').X D → StackInGroupoids.Hom E D → Prop,
          Q (g.vcomp p) q → stableMapUniversalSquareWith Y' n β' (some Q) := by
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y' n β'
  intro l g
  refine stableMapSquare_sliceData_of_withExtra Y n β P hP ?_
  intro p₀ mp hBG hBS hCG hCS B C iM iB iC p q b ib ip iq hiM hiB hiC h
  refine ⟨B, C, p, q, h, ?_, ?_⟩
  · intro Q hQ
    exact stableMapSquare_withExtra_of_sliceData Y n β p₀ mp hBG hBS hCG hCS
      iM iB iC p q b ib ip iq hiM hiB hiC Q hQ
  have t := stableMapPostcompSlice_transport_comparison Y Y' e he n β β' hβback
    p₀ p iM iB hiM mp ip
  intro Q hQ
  exact stableMapSquare_withExtra_of_comparison Y' n β' (l ≫ p₀) hBG hBS hCG hCS
    iB iC (sliceExtensionMap l ≫ p) q b ib iq hiB hiC t Q hQ

end HodgeAtoms.Stack
