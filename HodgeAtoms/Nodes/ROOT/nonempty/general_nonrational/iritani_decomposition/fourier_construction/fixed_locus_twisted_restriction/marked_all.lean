module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_face
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_all
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_two_term
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Sheaf

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

universe u

set_option backward.isDefEq.respectTransparency false

local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local irreducible] instCategoryDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "π[" x "," y "]" => TauCeti.Stack.twoFiberProduct.fst.{1,0} x y
local notation "ρ[" x "," y "]" => TauCeti.Stack.twoFiberProduct.snd.{1,0} x y
local notation "U[" x "," y "," m "]" => (⟨twoFibreProductStack x y, (π[x,y]).vcomp (StackOver.toBase m)⟩ : StackOver _)
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
local notation "Base" S:arg => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)
variable {S Y : Scheme.{0}} (T : Grp (Over S)) [Flat T.X.hom]
    {M : StackOver S} {B C : StackInGroupoids.{0}}
    {g p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) g p}
    {a : DmStackGroupAction (G := T.X) M.X M.toBase}
    {hi : a.smul.vcomp p = (pr[T.X,M]).vcomp p}
    (K : TwoFiberProductActionPackage g p q ψ a hi)
    {y : Y ⟶ S} [Smooth y] {baseDim : ℤ}
    {lift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom (twoFibreProductStack g q) (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := twoFibreProductStack g q) y baseDim M g q π[g,q] ρ[g,q]
      (twoFibreProductComm g q) lift)
    {b : DmStackGroupAction (G := T.X) B D.b}
    (t : DmStackGroupAction (G := T.X) C D.h)
    (ht : t.smul = pr[T.X,⟨C,D.h⟩])
    {actY : DmStackGroupAction (G := T.X) (schemeStack Y) (schemeStackMap y)}
    (mF : EquivariantDmStackMorphism (twoFibreProductStack g q) (schemeStack Y)
      ((π[g,q]).vcomp M.toBase) (schemeStackMap y) D.F K.action actY)
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
    (hb : b.smul = pr[T.X,⟨B,D.b⟩])
include ht hb mF in
/-- Choose the comparison and loop independently of the character.
Every compatible triple of spectral retracts then gives both distinguished triangles. -/
theorem bigJFixed_marked_all (hf : M.toBase = g.vcomp D.b)
    {actS : DmStackGroupAction (G := T.X) (Base S).X (Base S).toBase}
    {m : EquivariantDmStackMorphism M.X (Base S).X M.toBase (Base S).toBase M.toBase a actS}
    (hs : actS.smul = pr[T.X,Base S])
    (hS : IsAlgebraicStack (schemeStack S))
    (hV : IsAlgebraicStack (groupSchemeActionProduct T.X (Base S)).X)
    (E : EquivariantPerfectObstructionTheory (X := M) (Y := Base S) m D.hM hS hGM hV inferInstance)
    (B' : RelativeDmCotangentPresentation m.onProduct)
    (U : StackCotangentTransitivityForComposite g D.b D.hM D.hB hS D.pot.presentation
      (hf ▸ E.underlying.presentation))
    (A : StableMapAbsoluteObstructionTheory g D.b M.toBase hf D.hM D.hB hS D.pot E.underlying.presentation U)
    (ha' : E.underlying.presentation.base = schemeStackSmoothAtlas S)
    (e₀ : E.E ≅ A.homotopyFiber.fiber)
    (hr₀ : HEq E.underlying.morphism (e₀.hom ≫ A.morphism))
    (dE : EquivariantActionGroupoidDescent S T.X D.hM a (DerivedCategory.Q.obj D.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) E.linearization.hTriple (smallEtaleHasDerivedCategory _))
    (src : IsMarkedPostcompositionSource T hGM E.linearization.hTriple D K.projection mF dE)
    (hi₀ : IsEquivariantDerivedHom D.hM a E.sourceDescent dE (e₀.hom ≫ A.homotopyFiber.inclusion))
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (j : St Q ⟶ St (groupSchemeActionProduct T.X M).X) (τ : St Q ⟶ St M.X)
    (ep : j ≫ pr[T.X,M] ≅ τ) (ea : j ≫ a.smul ≅ τ)
    (z : Over.mk (𝟙 S) ⟶ T.X)
    (hj : j.vcomp (actFst (G := T.X) M.toBase) = τ.vcomp (M.toBase.vcomp (schemeStackMap z.left)))
    {f : St Q ⟶ St B} (c : τ ≫ g ≅ f ≫ 𝟙 _) (η : f ≅ f) :
    let p₀ : St (groupSchemeActionProduct T.X M).X ⟶ St M.X := pr[T.X,M]
    let w : p₀ ≫ g ≅ a.smul ≫ g := whiskerLeftIso (B := SchPseudofunctor.{0}) p₀ ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) a.smul ψ.symm
    (∀ V x, (g.app V).toFunctor.map (cellAt ep.hom V x) ≫ cellAt c.hom V x ≫ cellAt η.hom V x =
      cellAt w.hom V ((j.app V).toFunctor.obj x) ≫
        (g.app V).toFunctor.map (cellAt ea.hom V x) ≫ cellAt c.hom V x) →
    let H₀ := dmStackDerivedPullback τ D.hM hQ
    let L := dmStackDerivedPullback j hGM hQ
    let V := DerivedCategory.Q.obj D.pot.resolution
    let K₀ := E.underlying.presentation.cotangentObject D.hM hS
    let δ := (dmCotangentActionDescent (X := M) (Y := Base S) (actX := a) (actY := actS)
      (f := M.toBase) m D.hM hS hGM hV E.underlying.presentation B' inferInstance E.linearization.hTriple).descentIso
    let ep' := dmEtaleDerivedTriangleComparison p₀ j τ ep hGM D.hM hQ
    let ea' := dmEtaleDerivedTriangleComparison a.smul j τ ea hGM D.hM hQ
    let u₀ := ep'.inv.app E.E ≫ L.map E.sourceDescent.descentIso.hom ≫ ea'.hom.app E.E
    let v₀ := ep'.inv.app V ≫ L.map dE.descentIso.hom ≫ ea'.hom.app V
    let k := ep'.inv.app K₀ ≫ L.map δ.hom ≫ ea'.hom.app K₀
    let d := ea'.inv.app K₀ ≫ L.map δ.inv ≫ ep'.hom.app K₀
    let U₀ := H₀.obj E.E
    let V₀ := H₀.obj V
    let r := H₀.map E.underlying.morphism
    let l := H₀.map D.pot.morphism
    let a₀ := H₀.map (e₀.hom ≫ A.homotopyFiber.inclusion)
    let b₀ := l ≫ H₀.map U.transitivity
    let t₀ := (λ_ f) ≪≫ η ≪≫ (ρ_ f).symm
    let p' := inducedEtaleRingedToposMorphism τ D.hM hQ
    letI := unboundedTotalDirectImageCommShift p'
    letI : H₀.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p').derivedAdj.leftAdjointCommShift ℤ
    let S₀ := H₀.obj (U.pullback⟦(1 : ℤ)⟧)
    let j₀ := H₀.map (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧') ≫ (H₀.commShiftIso 1).hom.app E.E
    Triangle.mk a₀ b₀ j₀ ∈ distTriang _ ∧
    ∃ (F : RelativeDmCotangentPresentation f) (F' : RelativeDmCotangentPresentation (f ≫ D.b))
      (Z : StackCotangentTransitivityForComposite f D.b hQ D.hB hS F F')
      (_hd : F'.base = schemeStackSmoothAtlas S)
      (y : Z.pullback ≅ Z.pullback)
      (e : H₀.obj U.pullback ≅ Z.pullback),
    let v := (dmDerivedPullbackIdentityIso Q hQ).inv.app (F.cotangentObject hQ D.hB) ≫
      (RelativeDmCotangentDescent hQ hQ D.hB D.hB f f (𝟙 _) (𝟙 _) t₀ F F).val
    let g₀ := relativeDmCotangentChangeBaseMap D.b _ Z.chartComparison hQ D.hB hS
    let j := (H₀.commShiftIso 1).app U.pullback ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e
    let n := j.inv ≫ j₀ ≫ r⟦(1 : ℤ)⟧'
    (𝟙 _ ≫ g₀ = g₀ ≫ v ∧ v ≫ Z.transitivity = Z.transitivity ≫ y.hom⟦(1 : ℤ)⟧' ∧
      y.hom⟦(1 : ℤ)⟧' ≫ Z.middle = Z.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' ∧
      y.hom⟦(1 : ℤ)⟧' ≫ n ≫ d⟦(1 : ℤ)⟧' = n) ∧
    H₀.map U.transitivity ≫ j.hom =
      (RelativeDmCotangentDescent D.hM hQ D.hB D.hB g f τ (𝟙 _) c D.pot.presentation F).val ≫ Z.transitivity ∧
    ∀ (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (St Q))) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (St Q))))
    {X₁ X₂ X₃ : DerivedCategory (DifferentialStackModules Q)}
    (P₁ : Retract X₁ U₀) (P₂ : Retract X₂ V₀) (P₃ : Retract X₃ (H₀.obj K₀)),
    bigJFixed_spectral_retract (u₀ - derivedUnitAction (Z := Q) σ U₀) P₁ →
    bigJFixed_spectral_retract (v₀ - derivedUnitAction (Z := Q) σ V₀) P₂ →
    bigJFixed_spectral_retract (k - derivedUnitAction (Z := Q) σ (H₀.obj K₀)) P₃ →
    let x := y.hom⟦(1 : ℤ)⟧' - derivedUnitAction (Z := Q) σ (Z.pullback⟦(1 : ℤ)⟧)
    ∃ (W : DerivedCategory (DifferentialStackModules Q)) (P : Retract W S₀)
      (P₄ : Retract W (Z.pullback⟦(1 : ℤ)⟧)),
      b₀ ≫ P.r ≫ P.i = P₂.r ≫ P₂.i ≫ b₀ ∧
      j₀ ≫ P₁.r⟦(1 : ℤ)⟧' ≫ P₁.i⟦(1 : ℤ)⟧' = P.r ≫ P.i ≫ j₀ ∧
      bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) P₄ ∧
      b₀ ≫ j.hom ≫ P₄.r ≫ P₄.i = P₂.r ≫ P₂.i ≫ b₀ ≫ j.hom ∧ IsIso (P.i ≫ j.hom ≫ P₄.r) ∧
      a₀ ≫ P₂.r ≫ P₂.i = P₁.r ≫ P₁.i ≫ a₀ ∧
      r ≫ P₃.r ≫ P₃.i = P₁.r ≫ P₁.i ≫ r ∧
      Triangle.mk (P₁.i ≫ a₀ ≫ P₂.r) (P₂.i ≫ b₀ ≫ P.r) (P.i ≫ j₀ ≫ P₁.r⟦(1 : ℤ)⟧') ∈ distTriang _ ∧
      ∃ δ, Triangle.mk (P₁.i ≫ a₀ ≫ P₂.r) (P₂.i ≫ b₀ ≫ j.hom ≫ P₄.r) δ ∈ distTriang _ := by
  intro p₀ w hη H₀ L V K₀ δ ep' ea' u₀ v₀ k d U₀ V₀ r l a₀ b₀ t₀ p' S₀ j₀
  have hv := bigJFixed_source_face (M := M) T K D t ht mF hGM E.linearization.hTriple hb hf dE src
    hQ j τ ep ea z hj c η hη
  obtain ⟨s,hs₁,hs₂⟩ := bigJFixed_point_section M T.X z
  obtain ⟨b',u',H,he⟩ := bigJFixed_dl_fixed (act := a) (actS := actS) M m z s (eqToIso hs₁) hs₂
    D.hM hS hGM hV inferInstance E.linearization.hTriple hs E.underlying.presentation B' hQ τ j hj ep ea w c η hη
  have hw := perfectAmplitudeComplex_of_twoTerm D.hM E.underlying.resolution
    E.underlying.boundedBelow E.underlying.boundedAbove
    (by rintro n (rfl|rfl); exact E.underlying.finiteLocallyFreeMinusOne; exact E.underlying.finiteLocallyFreeZero)
  refine bigJFixed_source_all D.b D.hM hQ D.hB hS D.hB_dim.2.1 hf D.pot E.underlying.presentation U A
    ha' hw e₀ E.underlying.morphism hr₀ u' c b' η H u₀ v₀ k d ?_ ?_ ?_ he hv
  · exact bigJFixed_translateSquare
      (P := dmStackDerivedPullback p₀ D.hM hGM) (A := dmStackDerivedPullback a.smul D.hM hGM)
      L ep' ea' E.sourceDescent.descentIso dE.descentIso _ ((isEquivariantDerivedHom_iff _ _ _ _ _).mp hi₀)
  · exact bigJFixed_translateSquare
      (P := dmStackDerivedPullback p₀ D.hM hGM) (A := dmStackDerivedPullback a.smul D.hM hGM)
      L ep' ea' E.sourceDescent.descentIso δ _ ((isEquivariantDerivedHom_iff _ _ _ _ _).mp (E.equivariant B'))
  · unfold d
    rw [← Category.assoc (ea'.inv.app K₀) (L.map δ.inv) (ep'.hom.app K₀)]
    exact (ep'.symm.app K₀ ≪≫ L.mapIso δ ≪≫ ea'.app K₀).inv_hom_id

end HodgeAtoms.Stack
