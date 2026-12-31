module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_iteration.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cell_change_exists.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_trivialization.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_restrict
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_transport_qc
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.cartesian_atlas
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_algebra.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.etale_object_quasi_compact_of_compact_points
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_transport_exists.api

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms

attribute [local instance] FrameChartAlgebraData.cr FrameChartAlgebraData.alg

attribute [local instance] FrameSchemeChart.aff

set_option backward.isDefEq.respectTransparency false in
/-- The atlas module admits coordinates on a common system of tests carrying a Hopf algebra coaction and equivariant changes along classifying cells. -/
theorem frameTestSystemForAtlas
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of ℂ))} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)
    (p : SmoothAtlas M.X.toSchPseudofunctor)
    (fr : EquivariantFrameClassifyingMap (M := M) a p) :
    letI := fr.aff
    letI := fr.sm
    let X := (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism p.map hM (schemeStack_isDeligneMumford p.U))).obj
      (𝟙_ (DifferentialStackModules (schemeStack p.U)))
    ∃ (H : Grp (Over (Spec (CommRingCat.of ℂ))))
      (F : FrameTestSystem (S := Spec (CommRingCat.of ℂ)) (X := M.X) fr.g.left
        (quotientAtlasMap fr.D.X (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))) H
        (FrameAffineTest.U (X := M.X)) FrameAffineTest.v),
      Nonempty (FrameAtlasCoordinates F X) ∧ Nonempty (FrameTestAlgebra F) ∧
        Nonempty (FrameCellChange F) := by
  have := fr.aff
  have := fr.sm
  let y := quotientAtlasMap fr.D.X (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))
  let z := fr.g.left
  obtain ⟨cell,hlift⟩ := (isTwoCartesian_swap fr.cart).exists_lift_isEquivalence
  let L := TauCeti.Stack.twoFiberProduct.lift.{1,0} z y p.map (p.map.vcomp M.toBase) cell
  let θ := (TauCeti.Stack.twoFiberProduct.liftCompFst z y p.map (p.map.vcomp M.toBase) cell).symm
  obtain ⟨H,hH,F,hR⟩ := frameTestSystemExists fr (FrameAffineTest.U (X := M.X)) FrameAffineTest.v
  obtain ⟨C⟩ := frameTestAtlasCoordinates F (schemeStack_isDeligneMumford p.U) hM p.map L θ hlift hR
  obtain ⟨K⟩ := frameTestAlgebraExists F
  obtain ⟨c⟩ := frameCellChangeExists (B := (quotientStackOver fr.D.X (Over.mk
    (𝟙 (Spec (CommRingCat.of ℂ))))).X) F
  exact ⟨H,F,⟨C⟩,⟨K⟩,⟨c⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- A lift of an affine chart to the frame atlas identifies the coaction on its test algebra with the regular coaction. -/
theorem frameTestChartRegular
    {M : StackOver (Spec (CommRingCat.of ℂ))}
    {T : Over (Spec (CommRingCat.of ℂ))} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)
    (p : SmoothAtlas M.X.toSchPseudofunctor)
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {H : Grp (Over (Spec (CommRingCat.of ℂ)))} :
    letI := fr.aff
    letI := fr.sm
    ∀ (F : FrameTestSystem (S := Spec (CommRingCat.of ℂ)) (X := M.X) fr.g.left
      (quotientAtlasMap fr.D.X (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))) H
      (FrameAffineTest.U (X := M.X)) FrameAffineTest.v)
      (K : FrameTestAlgebra F) {X : DifferentialStackModules M.X} (C : FrameAtlasCoordinates F X),
    ∀ (V : FrameSchemeChart M.X) (s : V.U ⟶ p.U),
      ((p.map.app ⟨op V.U⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅
        ((V.v).app ⟨op V.U⟩).toFunctor.obj ⟨⟨𝟙 V.U⟩⟩) →
      let D := frameChartAlgebraOfTests K C
      ∃ (_ : Algebra ℂ Γ(V.U, ⊤))
        (r : (structureSheafCommRing M.X.toSchPseudofunctor).obj.obj (op V.obj) ≃+* Γ(V.U, ⊤))
        (b : D.B V ≃ₐ[ℂ] D.H ⊗[ℂ] Γ(V.U, ⊤)),
        (∀ c, b (D.scalar V c) = 1 ⊗ₜ[ℂ] r c) ∧
        ∀ x, Algebra.TensorProduct.map (AlgHom.id ℂ D.H) b.toAlgHom (D.θ V x) =
          (TensorProduct.assoc ℂ D.H D.H Γ(V.U, ⊤)) (Algebra.TensorProduct.map
            (Bialgebra.comulAlgHom ℂ D.H) (AlgHom.id ℂ _) (b x)) := by
  have := fr.aff
  have := fr.sm
  intro F K X C V s hs
  let i : FrameAffineTest M.X := { U := V.U, v := V.v, aff := V.aff }
  obtain ⟨w,hw,hm⟩ := frameTestTrivialization fr F i s hs
  obtain ⟨alg,b,hb,hθ⟩ := K.regular i w hw hm
  exact ⟨alg,C.a V,b,fun r => hb (C.a V r),hθ⟩

set_option backward.isDefEq.respectTransparency false in
/-- The tensor family of a quasi-coherent module in frame coordinates has quasi-coherent terms and natural transport respecting its coaction. -/
theorem frameTensorCoordinateTransport
    {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    {z : X.toSchPseudofunctor ⟶ B}
    {e : (schemeStack (Spec (CommRingCat.of ℂ))).toSchPseudofunctor ⟶ B}
    {H : Grp (Over (Spec (CommRingCat.of ℂ)))}
    {F : FrameTestSystem z e H (FrameAffineTest.U (X := X)) FrameAffineTest.v}
    {M : DifferentialStackModules X}
    (K : FrameTestAlgebra F) (C : FrameAtlasCoordinates F M) (hX : IsDeligneMumford X)
    (q : StackInGroupoids.Hom X (schemeStack (Spec (CommRingCat.of ℂ))))
    (hq : M.IsQuasicoherent) (c : FrameCellChange F)
    (n : FrameChartTensorData (frameChartAlgebraOfTests K C)) :
    (∀ Z, (n.N.obj Z).IsQuasicoherent) ∧
    ∃ b : ∀ Z, FrameSectionTransport hX z (n.N.obj Z),
      (∀ {Z Z'} (g : Z ⟶ Z'), FrameSectionTransportMorphism (b Z) (b Z') (n.N.map g)) ∧
      ∀ Z, FrameSectionTransportMorphism (b Z)
        (b ((tensorRight (ModuleCat.of ℂ (frameChartAlgebraOfTests K C).H)).obj Z)) (n.δ.app Z) := by
  obtain ⟨δ,hδ,⟨E⟩⟩ := frameTensorCoordinatesExist K C hX q hq n
  refine ⟨fun Z => frameCoproductQuasicoherent hq (E.I Z) (E.l Z),?_⟩
  have he : δ = n.δ := eq_of_heq hδ
  have E' : FrameTensorCoordinates K C hX n.N n.δ := he ▸ E
  exact frameTensorTransportExists E' c
    (frameTensorCoordinatesRestrict E') (frameTensorCoordinatesIterated E' hq)

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the family indexed by all affine étale scheme charts to the given charts with regular coaction, preserving the specified property of the tensor functor. -/
theorem frameSchemeRegularRestriction
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    (P : ∀ (H : CommHopfAlgCat.{0} ℂ)
      (N : ModuleCat.{0} ℂ ⥤ DifferentialStackModules M.X),
      (N ⟶ tensorRight (ModuleCat.of ℂ H) ⋙ N) → Prop)
    (p : SmoothAtlas M.X.toSchPseudofunctor)
    {J : Type} (A : J → Scheme.{0}) [∀ j, IsAffine (A j)]
    (v : ∀ j, StackInGroupoids.Hom (schemeStack (A j)) M.X)
    (hv : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (v j)) :
    let V (j : J) : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
      ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (A j), v j, hv j⟩
    let O := structureSheafCommRing M.X.toSchPseudofunctor
    let X : SheafOfModules.{1} (ringCatSheaf O) := (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism p.map hM (schemeStack_isDeligneMumford p.U))).obj
      (𝟙_ (DifferentialStackModules (schemeStack p.U)))
    let W := FrameSchemeChart.obj (X := M.X)
    ∀ (f : J → FrameSchemeChart M.X) (_ : ∀ j, f j = { U := A j, v := v j, aff := inferInstance, et := hv j })
      (D : FrameChartAlgebraData (R := ringCatSheaf O) ℂ W X) (n : FrameChartTensorData D),
      (∀ j, (∃ (_ : Algebra ℂ Γ(A j, ⊤)) (r : O.obj.obj (op (W (f j))) ≃+* Γ(A j, ⊤))
        (b : D.B (f j) ≃ₐ[ℂ] D.H ⊗[ℂ] Γ(A j, ⊤)),
        (∀ c, b (D.scalar (f j) c) = 1 ⊗ₜ[ℂ] r c) ∧
        ∀ x, Algebra.TensorProduct.map (AlgHom.id ℂ D.H) b.toAlgHom (D.θ (f j) x) =
          (TensorProduct.assoc ℂ D.H D.H Γ(A j, ⊤)) (Algebra.TensorProduct.map
            (Bialgebra.comulAlgHom ℂ D.H) (AlgHom.id ℂ _) (b x)))) →
      P D.H n.N n.δ →
    ∃ (D : FrameChartAlgebraData (R := ringCatSheaf O) ℂ V X) (n : FrameChartTensorData D),
      (∀ Z, ∃ B : Type, Nonempty ((∐ fun _ : B => X) ≅ n.N.obj Z)) ∧
      (∀ j, (∃ (_ : Algebra ℂ Γ(A j, ⊤)) (r : O.obj.obj (op (V j)) ≃+* Γ(A j, ⊤))
        (b : D.B j ≃ₐ[ℂ] D.H ⊗[ℂ] Γ(A j, ⊤)),
        (∀ c, b (D.scalar j c) = 1 ⊗ₜ[ℂ] r c) ∧
        ∀ x, Algebra.TensorProduct.map (AlgHom.id ℂ D.H) b.toAlgHom (D.θ j x) =
          (TensorProduct.assoc ℂ D.H D.H Γ(A j, ⊤)) (Algebra.TensorProduct.map
            (Bialgebra.comulAlgHom ℂ D.H) (AlgHom.id ℂ _) (b x)))) ∧
      P D.H n.N n.δ := by
  intro V O X W f hf
  refine frameAtlasRegularRestriction (M := M) hM P p (FrameSchemeChart.U (X := M.X))
    FrameSchemeChart.v FrameSchemeChart.et A v hv
    (fun B hB u hu => ⟨{ U := B, v := u, aff := hB, et := hu },rfl⟩) f ?_
  funext j
  change W (f j) = V j
  rw [hf]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An affine scheme chart is a quasi-compact object of the small étale site of a Deligne–Mumford stack. -/
theorem frameSchemeChartQuasiCompact
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (V : FrameSchemeChart X) :
    Stacks.CategoryTheory.GrothendieckTopology.IsQuasiCompactObject
      (etaleTopology X.toSchPseudofunctor) V.obj :=
  etaleObject_isQuasiCompactObject_of_compactScheme X hX V.obj V.U inferInstance (Iso.refl _)

end HodgeAtoms
