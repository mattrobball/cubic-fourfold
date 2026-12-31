module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_linearization.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_transport_qc
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.cartesian_atlas

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms

attribute [local instance] FrameChartAlgebraData.cr FrameChartAlgebraData.alg

/-- A linearization on the vector space tensors natural in linear maps and compatible with the natural coaction. -/
structure FrameTensorLinearization
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of ℂ))} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T M).X)
    (ht : IsDeligneMumford (tripDom (G := T) M.toBase))
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (N : ModuleCat.{0} ℂ ⥤ DifferentialStackModules M.X)
    (δ : N ⟶ tensorRight (ModuleCat.of ℂ H) ⋙ N) where
  lin : ∀ Z, DmStackModuleLinearization (Spec (CommRingCat.of ℂ)) T hM a hG ht (N.obj Z)
  naturality : ∀ {Z Z'} (g : Z ⟶ Z'),
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor T M) hM hG).map (N.map g) ≫
      (lin Z').lin.hom = (lin Z).lin.hom ≫ (dmModulePullback a.smul hM hG).map (N.map g)
  compatible : ∀ Z,
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor T M) hM hG).map (δ.app Z) ≫
      (lin ((tensorRight (ModuleCat.of ℂ H)).obj Z)).lin.hom =
      (lin Z).lin.hom ≫ (dmModulePullback a.smul hM hG).map (δ.app Z)

attribute [local instance] FrameSchemeChart.aff

set_option backward.isDefEq.respectTransparency false in
/-- Equivariant changes between frame tests induce a linearization of the tensor family of a quasi-coherent module in frame coordinates. -/
theorem frameTensorLinearizationOfCoordinates
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of ℂ))} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T M).X)
    (ht : IsDeligneMumford (tripDom (G := T) M.toBase))
    (p : SmoothAtlas M.X.toSchPseudofunctor)
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {H : Grp (Over (Spec (CommRingCat.of ℂ)))} :
    letI := fr.aff
    letI := fr.sm
    ∀ (F : FrameTestSystem (S := Spec (CommRingCat.of ℂ)) (X := M.X) fr.g.left
      (quotientAtlasMap fr.D.X (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))) H
      (FrameAffineTest.U (X := M.X)) FrameAffineTest.v)
      (K : FrameTestAlgebra F) {X : DifferentialStackModules M.X} (C : FrameAtlasCoordinates F X),
    X.IsQuasicoherent → FrameCellChange F →
    ∀ n : FrameChartTensorData (frameChartAlgebraOfTests K C),
      Nonempty (FrameTensorLinearization (M := M) hM a hG ht
        (H := (frameChartAlgebraOfTests K C).H) n.N n.δ) := by
  have := fr.aff
  have := fr.sm
  intro F K X C hq c n
  obtain ⟨hN,b,hn,hd⟩ := frameTensorCoordinateTransport K C hM M.toBase hq c n
  obtain ⟨lin,hnat,hco⟩ := frameSectionTensorLinearization hM a hG ht fr
    (H := (frameChartAlgebraOfTests K C).H) n.N n.δ hN b hn hd
  exact ⟨lin,hnat,hco⟩

set_option backward.isDefEq.respectTransparency false in
/-- For an equivariantly classified frame atlas and a family of affine étale charts with lifts, the atlas coaction and its vector space tensors admit compatible linearizations. The tensors are sums of the atlas algebra and the section coaction on each chart is regular. -/
theorem frameLinearizedAtlasCoaction
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of ℂ))} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T M).X)
    (ht : IsDeligneMumford (tripDom (G := T) M.toBase))
    (p : SmoothAtlas M.X.toSchPseudofunctor)
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {J : Type} (A : J → Scheme.{0}) [∀ j, IsAffine (A j)]
    (v : ∀ j, StackInGroupoids.Hom (schemeStack (A j)) M.X)
    (hv : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (v j))
    (hl : ∀ j, ∃ s : A j ⟶ p.U, Nonempty
      (((p.map.app ⟨op (A j)⟩).toFunctor.obj ⟨⟨s⟩⟩) ≅
       (((v j).app ⟨op (A j)⟩).toFunctor.obj ⟨⟨𝟙 (A j)⟩⟩))) :
    let V (j : J) : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
      ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (A j), v j, hv j⟩
    let O := structureSheafCommRing M.X.toSchPseudofunctor
    let X : SheafOfModules.{1} (ringCatSheaf O) := (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism p.map hM (schemeStack_isDeligneMumford p.U))).obj
      (𝟙_ (DifferentialStackModules (schemeStack p.U)))
    ∃ (D : FrameChartAlgebraData (R := ringCatSheaf O) ℂ V X) (n : FrameChartTensorData D),
      (∀ Z, ∃ B : Type, Nonempty ((∐ fun _ : B => X) ≅ n.N.obj Z)) ∧
      (∀ j, (∃ (_ : Algebra ℂ Γ(A j, ⊤)) (r : O.obj.obj (op (V j)) ≃+* Γ(A j, ⊤))
        (b : D.B j ≃ₐ[ℂ] D.H ⊗[ℂ] Γ(A j, ⊤)),
        (∀ c, b (D.scalar j c) = 1 ⊗ₜ[ℂ] r c) ∧
        ∀ x, Algebra.TensorProduct.map (AlgHom.id ℂ D.H) b.toAlgHom (D.θ j x) =
          (TensorProduct.assoc ℂ D.H D.H Γ(A j, ⊤)) (Algebra.TensorProduct.map
            (Bialgebra.comulAlgHom ℂ D.H) (AlgHom.id ℂ _) (b x)))) ∧
      Nonempty (FrameTensorLinearization (M := M) hM a hG ht (H := D.H) n.N n.δ) := by
  classical
  have := fr.aff
  have := fr.sm
  have hp := (frameAtlasOfCartesian fr.D p.map fr.g fr.cart).2.2
  have hq := frameAtlasModuleQuasicoherent hM p hp
  obtain ⟨H,F,⟨C⟩,⟨K⟩,⟨c⟩⟩ := frameTestSystemForAtlas hM a p fr
  have := frameSchemeChartsDense M.X
  let D := frameChartAlgebraOfTests K C
  obtain ⟨n⟩ := frameChartTensorDataExists (frameSchemeChartQuasiCompact hM) D
  let f (j : J) : FrameSchemeChart M.X := { U := A j, v := v j, aff := inferInstance, et := hv j }
  refine frameSchemeRegularRestriction (M := M) hM
    (fun R N δ => Nonempty (FrameTensorLinearization (M := M) hM a hG ht (H := R) N δ))
    p A v hv f (fun _ => rfl) D n ?_ ?_
  · exact fun j => (hl j).elim fun s hs => hs.elim fun h => frameTestChartRegular a p fr F K C (f j) s h
  · exact frameTensorLinearizationOfCoordinates hM a hG ht p fr F K C hq c n

end HodgeAtoms
