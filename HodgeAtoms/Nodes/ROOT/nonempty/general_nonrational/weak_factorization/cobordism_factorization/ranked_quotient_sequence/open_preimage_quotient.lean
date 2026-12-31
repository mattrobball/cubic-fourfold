module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.equivariant_good_quotient

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- A good quotient of an invariant open of `X` pulls back to a good quotient of its preimage
under an equivariant open immersion whose image contains it. -/
theorem affineGoodQuotient_openPreimage_of_equivariant
    {V X : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] [ModObj 𝐆 (Over.mk v)]
    (x : X ⟶ 𝐒) {G' : Over 𝐒} [GrpObj G'] [ModObj G' (Over.mk x)] (e : 𝐆 ≅ G')
    (j : Over.mk v ⟶ Over.mk x) [IsOpenImmersion j.left]
    (hj : γ[𝐆, Over.mk v] ≫ j = (e.hom ⊗ₘ j) ≫ γ[G', Over.mk x])
    (S : X.Opens) (hS : S ≤ j.left.opensRange)
    (act : ModObj G' (Over.mk (S.ι ≫ x)))
    (hact : act.smul ≫ (Over.homMk S.ι rfl : Over.mk (S.ι ≫ x) ⟶ Over.mk x) =
      (G' ◁ (Over.homMk S.ι rfl : Over.mk (S.ι ≫ x) ⟶ Over.mk x)) ≫ γ[G', Over.mk x])
    {Q : Over 𝐒} (f : Over.mk (S.ι ≫ x) ⟶ Q) (hf : act.smul ≫ f = snd G' _ ≫ f)
    (hgood : affineGoodQuotient G' (Over.mk (S.ι ≫ x)) Q act f hf) :
    ∃ stable : (letI := action v
        ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ j.left ⁻¹ᵁ S → (u • y).val ∈ j.left ⁻¹ᵁ S),
      ∃ g : Over.mk ((j.left ⁻¹ᵁ S).ι ≫ v) ⟶ Q,
        g.left = j.left.resLE S (j.left ⁻¹ᵁ S) le_rfl ≫ f.left ∧
        ∃ hq : (openAction v (j.left ⁻¹ᵁ S) stable).smul ≫ g = snd 𝐆 _ ≫ g,
          affineGoodQuotient 𝐆 (Over.mk ((j.left ⁻¹ᵁ S).ι ≫ v)) Q
            (openAction v (j.left ⁻¹ᵁ S) stable) g hq := by
  let := act
  let P : V.Opens := j.left ⁻¹ᵁ S
  let iP : Over.mk (P.ι ≫ v) ⟶ Over.mk v := Over.homMk P.ι rfl
  let iS : Over.mk (S.ι ≫ x) ⟶ Over.mk x := Over.homMk S.ι rfl
  have hw : j.left ≫ x = v := Over.w j
  let α : Over.mk (P.ι ≫ v) ⟶ Over.mk (S.ι ≫ x) :=
    Over.homMk (j.left.resLE S P le_rfl) (by
      change j.left.resLE S P le_rfl ≫ S.ι ≫ x = P.ι ≫ v
      rw [Scheme.Hom.resLE_comp_ι_assoc, hw])
  have hα : α ≫ iS = iP ≫ j := by
    apply Over.OverMorphism.ext
    exact Scheme.Hom.resLE_comp_ι _ _
  have hrange : Set.range (P.ι ≫ j.left) = Set.range S.ι := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]
    change j.left '' (j.left ⁻¹' (S : Set X)) = (S : Set X)
    exact Set.image_preimage_eq_of_subset hS
  have : IsIso α.left := by
    have h1 : α.left = (IsOpenImmersion.isoOfRangeEq (P.ι ≫ j.left) S.ι hrange).hom := by
      rw [← cancel_mono S.ι, IsOpenImmersion.isoOfRangeEq_hom_fac]
      exact Scheme.Hom.resLE_comp_ι _ _
    rw [h1]
    infer_instance
  have : IsIso α := by
    have : IsIso ((Over.forget 𝐒).map α) := ‹IsIso α.left›
    exact isIso_of_reflects_iso α (Over.forget 𝐒)
  have key : ∀ (T : Over 𝐒) (t : T ⟶ 𝐆) (p : T ⟶ Over.mk (P.ι ≫ v)),
      lift t (p ≫ iP) ≫ γ[𝐆, Over.mk v] ≫ j =
        lift (t ≫ e.hom) (p ≫ α) ≫ act.smul ≫ iS := by
    intro T t p
    rw [hj, hact, lift_map_assoc, lift_whiskerLeft_assoc, Category.assoc, Category.assoc, hα]
  have hstable : letI := action v
      ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ P → (u • y).val ∈ P := by
    intro u y hy
    let := action v
    rw [translation_apply]
    have h1 : iP ≫ (translation v u).hom ≫ j =
        lift ((toUnit _ ≫ pointsEquiv.symm u) ≫ e.hom) α ≫ act.smul ≫ iS := by
      have h2 := key _ (toUnit _ ≫ pointsEquiv.symm u) (𝟙 _)
      rw [Category.id_comp, Category.id_comp] at h2
      rw [← h2, translation_eq, ← Category.assoc, TauCeti.comp_translation_hom]
      exact Category.assoc _ _ _
    have h3 := congrArg (fun k : Over.mk (P.ι ≫ v) ⟶ Over.mk x => k.left ⟨y.val, hy⟩) h1
    change j.left ((translation v u).hom.left y.val) ∈ S
    have h4 : j.left ((translation v u).hom.left y.val) =
        S.ι ((lift ((toUnit _ ≫ pointsEquiv.symm u) ≫ e.hom) α ≫ act.smul).left ⟨y.val, hy⟩) := by
      exact h3
    rw [h4]
    exact ((lift ((toUnit _ ≫ pointsEquiv.symm u) ≫ e.hom) α ≫ act.smul).left
      ⟨y.val, hy⟩).property
  refine ⟨hstable, ?_⟩
  let actP := openAction v P hstable
  have hmod : actP.smul ≫ iP = 𝐆 ◁ iP ≫ γ[𝐆, Over.mk v] :=
    (openAction_equivariant v P hstable).smul_hom
  have hαeq : actP.smul ≫ α = (e.hom ⊗ₘ α) ≫ act.smul := by
    have : Mono iS := Over.mono_of_mono_left iS
    rw [← cancel_mono iS, Category.assoc, hα, ← Category.assoc, hmod, Category.assoc, hj,
      Category.assoc, hact, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, hα]
  obtain ⟨hq, hg⟩ := affineGoodQuotient_of_equivariantIso (G := 𝐆) (G' := G')
    (W := Over.mk (P.ι ≫ v)) (W' := Over.mk (S.ι ≫ x)) e (asIso α) hαeq f hf hgood
  exact ⟨(asIso α).hom ≫ f, rfl, hq, hg⟩

end

end HodgeAtoms
