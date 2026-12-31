module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import Mathlib.Algebra.Homology.ShortComplex.Linear

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting.etale_comp_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

@[blueprint "affine_etale_module_hom_ext"]
theorem affineEtale_moduleHom_ext {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {H K : DifferentialStackModules X} (f g : H ⟶ K)
    (h : ∀ (U : AffineEtaleChart X) (s : H.val.obj (op U.object)),
      f.val.app (op U.object) s = g.val.app (op U.object) s) : f = g := by
  have _ := hX
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  induction V with | op V =>
  ext s
  obtain ⟨S, a, ha⟩ := V.V.property.exists_etaleAtlas
  let cov := S.affineCover
  let φ : ∀ i : cov.I₀, AlgSpace.ofScheme.obj (cov.X i) ⟶ V.V := fun i =>
    ObjectProperty.homMk (yoneda.map (cov.f i) ≫ a)
  have hφ_etale : ∀ i : cov.I₀, IsEtaleSpaceHom (φ i) := fun i => by
    refine isEtaleSpaceHom_comp_etaleAtlas (S := AlgSpace.ofScheme.obj (cov.X i))
      (yoneda.map (cov.f i)) ?_ a ha
    refine ⟨⟨cov.X i, 𝟙 _, .of_isIso _⟩, ?_⟩
    change Etale (yoneda.preimage (𝟙 _ ≫ yoneda.map (cov.f i)))
    rw [Category.id_comp, Functor.preimage_map]
    infer_instance
  let W : cov.I₀ → AlgebraicSpaceEtaleObject X.toSchPseudofunctor := fun i =>
    { V := AlgSpace.ofScheme.obj (cov.X i)
      v := (HodgeAtoms.Stack.ofPresheafHom (φ i).hom).vcomp V.v
      isEtale := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 (hφ_etale i)) V.isEtale }
  let g_mor : ∀ i : cov.I₀, W i ⟶ V := fun i =>
    (⟨φ i, Iso.refl _⟩ : EtaleSiteHom (W i) V)
  have hR_mem : Presieve.ofArrows W g_mor ∈ etalePrecoverage X.toSchPseudofunctor V := by
    rw [etalePrecoverage_mem_iff]
    refine ⟨?_, ?_⟩
    · rintro U u ⟨i⟩
      exact hφ_etale i
    · intro x
      obtain ⟨q, hq⟩ := exists_points_lift_of_isPullback
        (IsPullback.of_id_fst (f := 𝟙 V.V.obj)) ha x x (by simp)
      obtain ⟨t, rfl⟩ := Points.exists_rep q
      obtain ⟨L, hL, ⟨eL⟩⟩ := t.isSpecOfField
      have hone_ne_zero : (1 : L) ≠ 0 := by
        intro h10
        obtain ⟨x, y, hxy⟩ := hL.exists_pair_ne
        exact hxy (by rw [← mul_one x, ← mul_one y, h10, mul_zero, mul_zero])
      have hbot : (⊥ : Ideal L).IsPrime := by
        refine ⟨by rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_bot]; exact hone_ne_zero, ?_⟩
        intro a b hab
        by_cases ha : a = 0
        · exact Or.inl (Ideal.mem_bot.mpr ha)
        · by_cases hb : b = 0
          · exact Or.inr (Ideal.mem_bot.mpr hb)
          · exfalso
            obtain ⟨a', ha'⟩ := hL.mul_inv_cancel ha
            obtain ⟨b', hb'⟩ := hL.mul_inv_cancel hb
            apply hone_ne_zero
            calc
              (1 : L) = (a * a') * (b * b') := by rw [ha', hb', mul_one]
              _ = (a * b) * (a' * b') := by ring
              _ = 0 := by rw [Ideal.mem_bot.mp hab, zero_mul]
      have hspec_sub : ∀ z₁ z₂ : Spec L, z₁ = z₂ := fun z₁ z₂ => by
        apply PrimeSpectrum.ext
        ext a
        have hmem : ∀ z : PrimeSpectrum L, a ∈ z.asIdeal ↔ a = 0 := fun z =>
          ⟨fun ha => by
            by_contra ha0
            obtain ⟨b, hb⟩ := hL.mul_inv_cancel ha0
            exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (isUnit_iff_exists_inv.mpr ⟨b, hb⟩)),
          by rintro rfl; exact z.asIdeal.zero_mem⟩
        exact (hmem z₁).trans (hmem z₂).symm
      let p : t.S := eL.inv.base (⟨⊥, hbot⟩ : PrimeSpectrum L)
      let i : cov.I₀ := cov.idx (t.x.base p)
      have hsub : Set.range t.x.base ⊆ Set.range (cov.f i).base := by
        rintro _ ⟨y, rfl⟩
        have hy : y = p := by
          have h1 : eL.hom.base y = eL.hom.base p := hspec_sub _ _
          have h2 := congrArg eL.inv.base h1
          have h3 : ∀ z : t.S, eL.inv.base (eL.hom.base z) = z := fun z => by
            change (eL.hom ≫ eL.inv).base z = z
            rw [eL.hom_inv_id]
            rfl
          simpa only [h3] using h2
        subst hy
        exact cov.covers (t.x.base p)
      let lift_t : t.S ⟶ cov.X i := IsOpenImmersion.lift (cov.f i) t.x hsub
      refine ⟨W i, g_mor i, ⟨i⟩, Points.mk ⟨t.S, t.isSpecOfField, lift_t⟩, ?_⟩
      change Points.map (yoneda.map (cov.f i) ≫ a) (Points.mk ⟨t.S, t.isSpecOfField, lift_t⟩) = x
      rw [Points.map_mk]
      have hfac : (yoneda.map (cov.f i) ≫ a).app (op t.S) lift_t = a.app (op t.S) t.x := by
        change a.app (op t.S) (lift_t ≫ cov.f i) = a.app (op t.S) t.x
        rw [IsOpenImmersion.lift_fac]
      have hmk : Points.mk ⟨t.S, t.isSpecOfField, (yoneda.map (cov.f i) ≫ a).app (op t.S) lift_t⟩ =
          Points.map (a ≫ 𝟙 V.V.obj) (Points.mk t) := by
        rw [Category.comp_id, Points.map_mk]
        congr 2
      exact hmk.trans hq
  have hS_mem : Sieve.generate (Presieve.ofArrows W g_mor) ∈ etaleTopology X.toSchPseudofunctor V :=
    Precoverage.generate_mem_toGrothendieck hR_mem
  have hK_sheaf : Presieve.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (K.val.presheaf ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology X.toSchPseudofunctor)
        K.val.presheaf (forget AddCommGrpCat)).mp K.isSheaf)
  have hsep : (Presieve.ofArrows W g_mor).IsSeparatedFor (K.val.presheaf ⋙ forget AddCommGrpCat) :=
    Presieve.isSeparatedFor_iff_generate.mpr (hK_sheaf.isSeparated _ hS_mem)
  apply hsep.ext
  rintro U u ⟨i⟩
  let chart : AffineEtaleChart X :=
    { object := W i
      U := cov.X i
      chart := Iso.refl _
      A := Γ(cov.X i, ⊤)
      specIso := (cov.X i).isoSpec }
  have hnat_f : (K.val.presheaf ⋙ forget AddCommGrpCat).map (g_mor i).op (f.val.app (op V) s) =
      f.val.app (op (W i)) (H.val.map (g_mor i).op s) :=
    (ConcreteCategory.congr_hom (f.val.naturality (g_mor i).op) s).symm
  have hnat_g : (K.val.presheaf ⋙ forget AddCommGrpCat).map (g_mor i).op (g.val.app (op V) s) =
      g.val.app (op (W i)) (H.val.map (g_mor i).op s) :=
    (ConcreteCategory.congr_hom (g.val.naturality (g_mor i).op) s).symm
  exact hnat_f.trans ((h chart (H.val.map (g_mor i).op s)).trans hnat_g.symm)

end HodgeAtoms
