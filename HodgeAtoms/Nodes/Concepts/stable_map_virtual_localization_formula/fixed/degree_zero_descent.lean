module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_descent_restriction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_naturality.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_cell.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_composition.api

/-!
# Descent in degree zero and restriction of an action groupoid

A map from a complex to a module in degree zero which is compatible with descent data stays
compatible after restriction along a map of action groupoids.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The degree-zero comparison around a square of stacks: comparing first along `i` and then along
`g` is comparing along `f` and then along `i'`. -/
theorem dmDegreeZeroPullback_square {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) {M : DifferentialStackModules X}
    {N : DifferentialStackModules X'} (φ : (dmModulePullback f hX hX').obj M ⟶ N) :
    (dmDerivedPullbackSquareOfTwoCell i g f i' c hX hF hX' hF').hom.app (dmDegreeZero M) ≫
        (dmStackDerivedPullback i' hX' hF').map
          (dmDegreeZeroPullback f hX hX' M ≫ (DerivedCategory.singleFunctor _ 0).map φ) ≫
        dmDegreeZeroPullback i' hX' hF' N =
      (dmStackDerivedPullback g hF hF').map (dmDegreeZeroPullback i hX hF M) ≫
        dmDegreeZeroPullback g hF hF' ((dmModulePullback i hX hF).obj M) ≫
        (DerivedCategory.singleFunctor _ 0).map (squarePullbackMap hF hX hF' hX' i f g i' c φ) := by
  let ψ := (dmModulePullback i' hX' hF').map φ
  have h₁ := dmDegreeZeroPullback_comp f i' hX hX' hF' M ψ
  have h₂ := dmDegreeZeroPullback_two c hX hF' M
    ((dmModulePullbackComp i' f hF' hX' hX).inv.app M ≫ ψ)
  have h₃ := dmDegreeZeroPullback_comp i g hX hF hF' M (squarePullbackMap hF hX hF' hX' i f g i' c φ)
  have h₄ : (dmModulePullbackComp g i hF' hF hX).inv.app M ≫
      squarePullbackMap hF hX hF' hX' i f g i' c φ =
      (etalePullbackTwoIso hX hF' c).hom.app M ≫
        (dmModulePullbackComp i' f hF' hX' hX).inv.app M ≫ ψ := by
    rw [squarePullbackMap_def]
    exact Iso.inv_hom_id_app_assoc _ _ _
  rw [h₄] at h₃
  have hn := dmDegreeZeroPullback_naturality i' hX' hF' φ
  have h₅ : (dmDerivedPullbackSquareOfTwoCell i g f i' c hX hF hX' hF').hom.app (dmDegreeZero M) =
      (dmDerivedPullbackCompIso i g hX hF hF').inv.app (dmDegreeZero M) ≫
        (dmEtaleDerivedTwoMorphism hX hF' c).hom.app (dmDegreeZero M) ≫
        (dmDerivedPullbackCompIso f i' hX hX' hF').hom.app (dmDegreeZero M) := by
    unfold dmDerivedPullbackSquareOfTwoCell
    rfl
  rw [h₅, Functor.map_comp]
  simp only [Category.assoc]
  rw [hn, h₁, h₂, ← h₃]
  exact Iso.inv_hom_id_app_assoc _ _ _

/-- Restriction of a compatibility, in terms of functors: `B` and `A` compare the two ways around
the squares and `δ` is given by two maps with the same target. -/
private theorem compat_restrict {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Category* C₄] (i : C₁ ⥤ C₂) (p' a' : C₂ ⥤ C₄) (p a : C₁ ⥤ C₃) (h : C₃ ⥤ C₄)
    (B : i ⋙ p' ≅ p ⋙ h) (A : i ⋙ a' ≅ a ⋙ h) {K M : C₁} (κ : K ⟶ M) {P : C₂} (z : i.obj M ⟶ P)
    {N : C₃} (x : p.obj M ⟶ N) (y : a.obj M ⟶ N) {Q R S : C₄} (w : h.obj N ⟶ S)
    (zp : p'.obj P ⟶ Q) (za : a'.obj P ⟶ R) (b : Q ⟶ S) (c : R ⟶ S)
    (hb : B.hom.app M ≫ h.map x ≫ w = p'.map z ≫ zp ≫ b)
    (hc : A.hom.app M ≫ h.map y ≫ w = a'.map z ≫ za ≫ c)
    (δ : p.obj K ≅ a.obj K) (hδ : p.map κ ≫ x = δ.hom ≫ a.map κ ≫ y) :
    p'.map (i.map κ ≫ z) ≫ zp ≫ b =
      (B.app K ≪≫ h.mapIso δ ≪≫ (A.app K).symm).hom ≫ a'.map (i.map κ ≫ z) ≫ za ≫ c := by
  have hB : p'.map (i.map κ) ≫ B.hom.app M = B.hom.app K ≫ h.map (p.map κ) := B.hom.naturality κ
  have hA : a'.map (i.map κ) ≫ A.hom.app M = A.hom.app K ≫ h.map (a.map κ) := A.hom.naturality κ
  have hh := congrArg h.map hδ
  simp only [Functor.map_comp] at hh
  simp only [Functor.map_comp, Category.assoc, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Iso.app_inv, Functor.mapIso_hom]
  rw [← hb, ← hc, reassoc_of% hB, reassoc_of% hA, Iso.inv_hom_id_app_assoc, reassoc_of% hh]

/-- If a map `κ` from a complex to a module in degree zero is compatible with a descent
isomorphism `δ` and the comparisons `x`, `y` of the two pullbacks of the module, its restriction is
compatible with the restricted descent isomorphism. -/
theorem fixedObstructionDescentIso_degreeZero {F X TF TX : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hTF : IsDeligneMumford TF) (hTX : IsDeligneMumford TX)
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : Cell(TF, X; p'.vcomp i, h.vcomp p)) (after : Cell(TF, X; a'.vcomp i, h.vcomp a))
    {K : DerivedCategory (DifferentialStackModules X)} {M : DifferentialStackModules X}
    (κ : K ⟶ dmDegreeZero M) {N : DifferentialStackModules TX}
    (x : (dmModulePullback p hX hTX).obj M ⟶ N) (y : (dmModulePullback a hX hTX).obj M ⟶ N)
    [IsIso y]
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (hδ : (dmStackDerivedPullback p hX hTX).map κ ≫ dmDegreeZeroPullback p hX hTX M ≫
        (DerivedCategory.singleFunctor _ 0).map x =
      δ.hom ≫ (dmStackDerivedPullback a hX hTX).map κ ≫ dmDegreeZeroPullback a hX hTX M ≫
        (DerivedCategory.singleFunctor _ 0).map y)
    (β : (dmModulePullback p' hF hTF).obj ((dmModulePullback i hX hF).obj M) ⟶
      (dmModulePullback a' hF hTF).obj ((dmModulePullback i hX hF).obj M))
    (hβ : β ≫ squarePullbackMap hF hX hTF hTX i a a' h after y =
      squarePullbackMap hF hX hTF hTX i p p' h before x) :
    let φ := (dmStackDerivedPullback i hX hF).map κ ≫ dmDegreeZeroPullback i hX hF M
    (dmStackDerivedPullback p' hF hTF).map φ ≫
        dmDegreeZeroPullback p' hF hTF ((dmModulePullback i hX hF).obj M) ≫
        (DerivedCategory.singleFunctor _ 0).map β =
      (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ).hom ≫
        (dmStackDerivedPullback a' hF hTF).map φ ≫
        dmDegreeZeroPullback a' hF hTF ((dmModulePullback i hX hF).obj M) := by
  intro φ
  let s := DerivedCategory.singleFunctor (DifferentialStackModules TF) 0
  let x' := squarePullbackMap hF hX hTF hTX i p p' h before x
  let y' := squarePullbackMap hF hX hTF hTX i a a' h after y
  have hmain := compat_restrict (dmStackDerivedPullback i hX hF) (dmStackDerivedPullback p' hF hTF)
    (dmStackDerivedPullback a' hF hTF) (dmStackDerivedPullback p hX hTX)
    (dmStackDerivedPullback a hX hTX) (dmStackDerivedPullback h hTX hTF)
    (dmDerivedPullbackSquareOfTwoCell i p' p h before hX hF hTX hTF)
    (dmDerivedPullbackSquareOfTwoCell i a' a h after hX hF hTX hTF) κ
    (dmDegreeZeroPullback i hX hF M)
    (dmDegreeZeroPullback p hX hTX M ≫ (DerivedCategory.singleFunctor _ 0).map x)
    (dmDegreeZeroPullback a hX hTX M ≫ (DerivedCategory.singleFunctor _ 0).map y)
    (dmDegreeZeroPullback h hTX hTF N) _ _ (s.map x') (s.map y')
    (dmDegreeZeroPullback_square hF hX hTF hTX i p p' h before x)
    (dmDegreeZeroPullback_square hF hX hTF hTX i a a' h after y) δ hδ
  rw [← fixedObstructionDescentIso_def] at hmain
  have hy' : IsIso y' := isIso_squarePullbackMap hF hX hTF hTX i a a' h after y
  have hx' : s.map x' = s.map β ≫ s.map y' := by rw [← Functor.map_comp]; exact congrArg s.map hβ.symm
  have hs : IsIso (s.map y') := inferInstance
  rw [hx'] at hmain
  rw [← cancel_mono (s.map y')]
  simp only [Category.assoc]
  exact hmain

end HodgeAtoms
