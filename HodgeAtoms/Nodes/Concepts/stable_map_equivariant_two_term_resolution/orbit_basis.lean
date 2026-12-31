module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.charts
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.rank
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.transfer

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For a split torus acting on a separated finite type complex DM stack with DM action and triple products, there is a family of invertible scalar operators on the product and the two factors of the triple product with the character unit and multiplication identities. On projection pullbacks of quasi-coherent modules the operators give unique finite expansions for maps from pulled-back finite locally free modules. The outer operators are also independent on maps pulled back along the inner projection with quasi-coherent target. -/
theorem dmOrbitBasis {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T)
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (a : DmStackGroupAction (G := T.X) X.X X.toBase)
    (hp : IsDeligneMumford (groupSchemeActionProduct T.X X).X)
    (ht : IsDeligneMumford (tripDom (G := T.X) X.toBase)) :
    let S := Spec (CommRingCat.of ℂ)
    let R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X X) hX hp
    let A := dmModulePullback a.smul hX hp
    let U := dmModulePullback a.unitMap hp hX
    let M := dmModulePullback a.mulWhisker hp ht
    let D := dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hp ht
    let R' := dmModulePullback a.faceDrop hp ht
    let C := DifferentialStackModules (groupSchemeActionProduct T.X X).X
    let Z := DifferentialStackModules (tripDom (G := T.X) X.toBase)
    ∃ (I : Type) (c : I → (𝟭 C ≅ 𝟭 C)) (z y : I → (𝟭 Z ≅ 𝟭 Z)),
      (∀ i N, U.map ((c i).hom.app N) = 𝟙 (U.obj N)) ∧
      (∀ i N, D.map ((c i).hom.app N) = (z i).hom.app (D.obj N)) ∧
      (∀ i N, R'.map ((c i).hom.app N) = (y i).hom.app (R'.obj N)) ∧
      (∀ i N, M.map ((c i).hom.app N) = (z i).hom.app (M.obj N) ≫ (y i).hom.app (M.obj N)) ∧
      (∀ (B F : DifferentialStackModules X.X), SheafOfModules.isFiniteLocallyFree R B →
        SheafOfModules.isQuasicoherent R F → ∀ x : P.obj B ⟶ P.obj F,
        ∃ (s : Finset I) (w : I → (B ⟶ F)),
          x = ∑ i ∈ s, P.map (w i) ≫ (c i).hom.app (P.obj F)) ∧
      (∀ (B F : DifferentialStackModules X.X), SheafOfModules.isQuasicoherent R F →
        ∀ (s : Finset I) (w : I → (B ⟶ F)),
        (∑ i ∈ s, P.map (w i) ≫ (c i).hom.app (P.obj F)) = 0 → ∀ i ∈ s, w i = 0) ∧
      (∀ (B F : C), SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
        (groupSchemeActionProduct T.X X).X.toSchPseudofunctor)) F →
        ∀ (s : Finset I) (w : I → (B ⟶ F)),
        (∑ i ∈ s, R'.map (w i) ≫ (z i).hom.app (R'.obj F)) = 0 → ∀ i ∈ s, w i = 0) := by
  classical
  intro S R P A U M D R' C Z
  obtain ⟨r,⟨φ⟩⟩ := dmOrbitRank T hT
  have charts := dmOrbitCharts hX T a hp ht r φ
  let k := charts.choose
  let j := charts.choose_spec.choose
  have h := charts.choose_spec.choose_spec
  have faces := dmOrbitFaces hX T a hp ht r φ k j h.2.2.2.2.1 h.2.2.2.2.2
  let c := faces.choose
  let z := faces.choose_spec.choose
  let y := faces.choose_spec.choose_spec.choose
  have f := faces.choose_spec.choose_spec.choose_spec
  have ha := dmOrbitProjectionTransfer hX hp (groupSchemeActionProjectionPseudofunctor T.X X)
    r k h.1 h.2.2.1 c f.2.2.2.2.1
  have hb := dmOrbitProjectionTransfer (X:=groupSchemeActionProduct T.X X) hp ht a.faceDrop
    r j h.2.1 h.2.2.2.1 z f.2.2.2.2.2
  refine ⟨_,c,z,y,f.1,f.2.1,f.2.2.1,f.2.2.2.1,?_,fun B F hF => (ha B F hF).1,
    fun B F hF => (hb B F hF).1⟩
  intro B F hB hF
  have : B.IsFinitePresentation := hB.2
  exact (ha B F hF).2 ⟨hft,inferInstance⟩

end HodgeAtoms
