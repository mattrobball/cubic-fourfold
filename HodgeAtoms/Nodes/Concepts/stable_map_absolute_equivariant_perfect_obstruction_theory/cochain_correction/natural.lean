module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_comp.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_inverse.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

attribute [local instance] dmModulePullback_additive
local notation "ccShape" => ComplexShape.up ℤ

/-- A square of complexes gives a square of derived maps once both derived maps are computed
on complexes by an invertible comparison. -/
theorem cochainDescentNatural {K D E : Type*} [Category* K] [Category* D] [Category* E]
    {Q : K ⥤ D} {P F : D ⥤ E} {P' F' : K ⥤ E} (cp : Q ⋙ P ⟶ P') (cf : Q ⋙ F ⟶ F')
    {A B : K} (φ : A ⟶ B) [IsIso (cf.app B)]
    (s : P.obj (Q.obj A) ⟶ F.obj (Q.obj A)) (t : P.obj (Q.obj B) ⟶ F.obj (Q.obj B))
    (s' : P'.obj A ⟶ F'.obj A) (t' : P'.obj B ⟶ F'.obj B)
    (hs : s ≫ cf.app A = cp.app A ≫ s') (ht : t ≫ cf.app B = cp.app B ≫ t')
    (h : P'.map φ ≫ t' = s' ≫ F'.map φ) :
    P.map (Q.map φ) ≫ t = s ≫ F.map (Q.map φ) := by
  have hp : P.map (Q.map φ) ≫ cp.app B = cp.app A ≫ P'.map φ := cp.naturality φ
  have hf : F.map (Q.map φ) ≫ cf.app B = cf.app A ≫ F'.map φ := cf.naturality φ
  rw [← cancel_mono (cf.app B), Category.assoc, Category.assoc, ht, reassoc_of% hp, h, hf,
    reassoc_of% hs]

/-- For two maps of stacks with derived maps computed by maps of complexes, a square of
complexes gives a square of derived maps. -/
theorem dmCochainSquareDerived {X Y : StackInGroupoids.{u}} (p a : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (ha : IsIso (dmCochainPullbackComparison a hX hY))
    {A B : CochainComplex (DifferentialStackModules X) ℤ} (φ : A ⟶ B)
    (α : (dmStackDerivedPullback p hX hY).obj (DerivedCategory.Q.obj A) ⟶
      (dmStackDerivedPullback a hX hY).obj (DerivedCategory.Q.obj A))
    (β : (dmStackDerivedPullback p hX hY).obj (DerivedCategory.Q.obj B) ⟶
      (dmStackDerivedPullback a hX hY).obj (DerivedCategory.Q.obj B))
    (s : ((dmModulePullback p hX hY).mapHomologicalComplex ccShape).obj A ⟶
      ((dmModulePullback a hX hY).mapHomologicalComplex ccShape).obj A)
    (t : ((dmModulePullback p hX hY).mapHomologicalComplex ccShape).obj B ⟶
      ((dmModulePullback a hX hY).mapHomologicalComplex ccShape).obj B)
    (hs : α ≫ (dmCochainPullbackComparison a hX hY).app A =
      (dmCochainPullbackComparison p hX hY).app A ≫ DerivedCategory.Q.map s)
    (ht : β ≫ (dmCochainPullbackComparison a hX hY).app B =
      (dmCochainPullbackComparison p hX hY).app B ≫ DerivedCategory.Q.map t)
    (h : ∀ n : ℤ, (dmModulePullback p hX hY).map (φ.f n) ≫ t.f n =
      s.f n ≫ (dmModulePullback a hX hY).map (φ.f n)) :
    (dmStackDerivedPullback p hX hY).map (DerivedCategory.Q.map φ) ≫ β =
      α ≫ (dmStackDerivedPullback a hX hY).map (DerivedCategory.Q.map φ) := by
  refine cochainDescentNatural (dmCochainPullbackComparison p hX hY)
    (dmCochainPullbackComparison a hX hY) φ α β _ _ hs ht ?_
  have hc : ((dmModulePullback p hX hY).mapHomologicalComplex ccShape).map φ ≫ t =
      s ≫ ((dmModulePullback a hX hY).mapHomologicalComplex ccShape).map φ :=
    HomologicalComplex.hom_ext _ _ h
  exact (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map hc).trans (DerivedCategory.Q.map_comp _ _))

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)

/-- The derived descent map of a linearized complex is computed by the map of complexes whose
terms are the given linearizations. -/
theorem dmCochainLinearizationForward
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (C.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (C.d n (n + 1))) :
    let p : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X :=
      groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
    ∃ m : ((dmModulePullback p hX hG).mapHomologicalComplex ccShape).obj C ⟶
          ((dmModulePullback a.smul hX hG).mapHomologicalComplex ccShape).obj C,
      (∀ n : ℤ, (lin n).lin.hom = m.f n) ∧
      (linearizedCochainDescentIso hX a hG hT C lin diff (Iso.refl _)).hom ≫
        (dmCochainPullbackComparison a.smul hX hG).app C =
      (dmCochainPullbackComparison p hX hG).app C ≫ DerivedCategory.Q.map m := by
  dsimp only
  obtain ⟨j, hj, hj'⟩ := dmCochainLinearizationInverse hX a hG hT C lin diff
  have hi : ∀ n, IsIso (j.f n) := fun n => by
    rw [← hj n]
    exact (lin n).lin.isIso_inv
  have hI : IsIso j := HomologicalComplex.Hom.isIso_of_components j
  refine ⟨inv j, ?_, ?_⟩
  · intro n
    apply (cancel_epi (lin n).lin.inv).mp
    rw [Iso.inv_hom_id]
    have h := congrArg (fun k => HomologicalComplex.Hom.f k n) (IsIso.hom_inv_id j)
    exact ((congrArg (· ≫ (inv j).f n) (hj n)).trans h).symm
  · rw [CategoryTheory.Functor.map_inv, IsIso.eq_comp_inv, Category.assoc,
      ← hj', Iso.hom_inv_id_assoc]

/-- An equivariant map of linearized complexes commutes with the derived descent maps. -/
theorem linearizedCochainDescentIso_naturality
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    {A B : CochainComplex (DifferentialStackModules X) ℤ}
    (linA : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (A.X n))
    (diffA : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (A.d n (n + 1)) ≫ (linA (n + 1)).lin.hom =
        (linA n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (A.d n (n + 1)))
    (linB : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (B.X n))
    (diffB : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (B.d n (n + 1)) ≫ (linB (n + 1)).lin.hom =
        (linB n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (B.d n (n + 1)))
    (φ : A ⟶ B)
    (hφ : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map (φ.f n) ≫
        (linB n).lin.hom =
      (linA n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (φ.f n)) :
    let P := @dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
      (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG
      (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
    let F := @dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
      a.smul hX hG (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
    P.map (DerivedCategory.Q.map φ) ≫
      (linearizedCochainDescentIso (K := DerivedCategory.Q.obj B) hX a hG hT B linB diffB
        (Iso.refl (DerivedCategory.Q.obj B))).hom =
    (linearizedCochainDescentIso (K := DerivedCategory.Q.obj A) hX a hG hT A linA diffA
      (Iso.refl (DerivedCategory.Q.obj A))).hom ≫
      F.map (DerivedCategory.Q.map φ) := by
  dsimp only
  obtain ⟨s, hs, hs'⟩ := dmCochainLinearizationForward hX a hG hT A linA diffA
  obtain ⟨t, ht, ht'⟩ := dmCochainLinearizationForward hX a hG hT B linB diffB
  have hflat := dmCochainComparisonFlat a.smul hX hG
    (isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_groupSchemeAction a)
      (schemeStackMap_representableFlat G.hom))
  exact dmCochainSquareDerived _ a.smul hX hG hflat φ _ _ s t hs' ht' (fun n =>
    (congrArg (_ ≫ ·) (ht n).symm).trans ((hφ n).trans (congrArg (· ≫ _) (hs n))))

end HodgeAtoms
