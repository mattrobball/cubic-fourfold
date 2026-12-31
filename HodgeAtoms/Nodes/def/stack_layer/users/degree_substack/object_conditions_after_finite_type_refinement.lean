module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.prestable_family_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.genus_zero_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.descended_prestable_family
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.descended_prestable_map
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.comparison_before_saturation
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.refined_comparison
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_groupoids

/-! # Refining a finite-presentation descent diagram to a marked-map object -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Refine a specified finite-presentation descent diagram over `Spec A₀` (`A₀` a finitely
generated `R`-subalgebra of `A`) until it is an object of the marked-map groupoid over
`Spec A₁`, `A₀ ≤ A₁` finitely generated. The refined curve, sections, and map are the base
changes of the specified diagram, and the comparison back to the given object `ξ` is the
composite of the canonical comparison of the two base changes with the specified
underlying-diagram isomorphism. -/
@[blueprint "def.stack_layer.users.degree_substack.object_conditions_after_finite_type_refinement"]
theorem object_conditions_after_finite_type_refinement
    (R : Type u) [CommRing R]
    (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of R))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY]
    (n : ℕ) (A : Type u) [CommRing A] [Algebra R A]
    (ξ : MarkedMapObject sY (Spec.map (CommRingCat.ofHom (algebraMap R A))) n)
    (A₀ : Subalgebra R A) (hA₀ : A₀.FG)
    (C₀ : Scheme.{u})
    (π₀ : C₀ ⟶ Spec (.of A₀))
    (hproper : IsProper π₀) (hflat : Flat π₀)
    (hlfp : LocallyOfFinitePresentation π₀)
    (hqc : QuasiCompact π₀) (hqs : QuasiSeparated π₀)
    (x₀ : Fin n → (Spec (.of A₀) ⟶ C₀))
    (hsection : ∀ i, x₀ i ≫ π₀ = 𝟙 _)
    (f₀ : C₀ ⟶ Y)
    (hmapR : f₀ ≫ sY = π₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A₀)))
    (φ₀ : Spec (.of A) ⟶ Spec (.of A₀))
    (hφcanonical : φ₀ = Spec.map (CommRingCat.ofHom A₀.val.toRingHom))
    (hφR : φ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap R A₀)) =
      Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (e : pullback π₀ φ₀ ≅ ξ.of.obj.curve.total)
    (hebase : e.hom ≫ ξ.of.obj.curve.toBase = pullback.snd π₀ φ₀)
    (xU : Fin n → (Spec (.of A) ⟶ pullback π₀ φ₀))
    (hxUfst : ∀ i, xU i ≫ pullback.fst π₀ φ₀ = φ₀ ≫ x₀ i)
    (hxUsnd : ∀ i, xU i ≫ pullback.snd π₀ φ₀ = 𝟙 _)
    (hex : ∀ i, xU i ≫ e.hom = ξ.of.obj.curve.marking i)
    (hef : e.hom ≫ (ξ.of.obj.map ≫ pullback.fst _ _) = pullback.fst π₀ φ₀ ≫ f₀) :
    ∃ A₁ : Subalgebra R A,
      ∃ hA₁ : A₁.FG,
        ∃ hA₀₁ : A₀ ≤ A₁,
          let φ₀₁ : Spec (.of A₁) ⟶ Spec (.of A₀) :=
            Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁))
          ∃ φ₁ : Spec (.of A) ⟶ Spec (.of A₁),
            φ₁ = Spec.map (CommRingCat.ofHom A₁.val.toRingHom) ∧
            φ₁ ≫ φ₀₁ = φ₀ ∧
            ∃ η : MarkedMapObject sY (Spec.map (CommRingCat.ofHom (algebraMap R A₁))) n,
              ∃ e₁ : pullback π₀ φ₀₁ ≅ η.of.obj.curve.total,
                e₁.hom ≫ η.of.obj.curve.toBase = pullback.snd π₀ φ₀₁ ∧
                (∀ i, ∃ x₁ : Spec (.of A₁) ⟶ pullback π₀ φ₀₁,
                  x₁ ≫ pullback.fst π₀ φ₀₁ = φ₀₁ ≫ x₀ i ∧
                  x₁ ≫ pullback.snd π₀ φ₀₁ = 𝟙 _ ∧
                  x₁ ≫ e₁.hom = η.of.obj.curve.marking i) ∧
                e₁.hom ≫ (η.of.obj.map ≫ pullback.fst _ _) =
                  pullback.fst π₀ φ₀₁ ≫ f₀ ∧
                ∃ q : pullback η.of.obj.curve.toBase φ₁ ≅ pullback π₀ φ₀,
                  q.hom ≫ pullback.fst π₀ φ₀ =
                    pullback.fst η.of.obj.curve.toBase φ₁ ≫ e₁.inv ≫
                      pullback.fst π₀ φ₀₁ ∧
                  q.hom ≫ pullback.snd π₀ φ₀ =
                    pullback.snd η.of.obj.curve.toBase φ₁ ∧
                ∃ eU : pullback η.of.obj.curve.toBase φ₁ ≅ ξ.of.obj.curve.total,
                  eU.hom = q.hom ≫ e.hom ∧
                  eU.hom ≫ ξ.of.obj.curve.toBase = pullback.snd η.of.obj.curve.toBase φ₁ ∧
                  (∀ i, ∃ xU₁ : Spec (.of A) ⟶ pullback η.of.obj.curve.toBase φ₁,
                    xU₁ ≫ pullback.fst η.of.obj.curve.toBase φ₁ =
                      φ₁ ≫ η.of.obj.curve.marking i ∧
                    xU₁ ≫ pullback.snd η.of.obj.curve.toBase φ₁ = 𝟙 _ ∧
                    xU₁ ≫ eU.hom = ξ.of.obj.curve.marking i) ∧
                  eU.hom ≫ (ξ.of.obj.map ≫ pullback.fst _ _) =
                    pullback.fst η.of.obj.curve.toBase φ₁ ≫
                      (η.of.obj.map ≫ pullback.fst _ _) := by
  -- Compatibilities of canonical `Spec` maps.
  have h01R : ∀ {B C : Subalgebra R A} (h : B ≤ C),
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h))
        ≫ Spec.map (CommRingCat.ofHom (algebraMap R B))
      = Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
    intro B C h
    rw [← Spec.map_comp]
    congr 1
  -- Prestable refinement: descend the coarse diagram to a prestable family over `Spec Ap`.
  obtain ⟨Ap, hAp, hA0p, x1p, h1fst, h1snd, hPrestable, hDisj, hSmooth⟩ :=
    prestable_family_refinement R Y sY n A ξ A₀ hA₀ C₀ π₀ hproper hflat hlfp hqc hqs x₀
      hsection f₀ hmapR φ₀ hφcanonical hφR e hebase xU hxUfst hxUsnd hex hef
  let φ0p : Spec (.of Ap) ⟶ Spec (.of A₀) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA0p))
  have hφ0pDef : φ0p = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA0p)) := rfl
  obtain ⟨P, i, hi, hmarkP⟩ :=
    descended_prestable_family (Spec (.of A₀)) (Spec (.of Ap)) C₀ π₀ φ0p x1p h1snd hPrestable
      hDisj hSmooth
  let sAp : Spec (.of Ap) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R Ap))
  let sA0 : Spec (.of A₀) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R A₀))
  have hcompatF : φ0p ≫ sA0 = sAp := by rw [hφ0pDef]; exact h01R hA0p
  obtain ⟨F, iF, hFfst, hFtoBase, hFmark⟩ :=
    descended_prestable_map (Spec (.of A₀)) (Spec (.of Ap)) (Spec (.of R)) C₀ Y π₀ φ0p sY sAp sA0
      P i hi f₀ hmapR hcompatF
  let φB : Spec (.of A) ⟶ Spec (.of Ap) :=
    Spec.map (CommRingCat.ofHom Ap.val.toRingHom)
  have hφB : φB = Spec.map (CommRingCat.ofHom Ap.val.toRingHom) := rfl
  have hflatF : Flat F.curve.toBase := inferInstance
  have hlfpF : LocallyOfFinitePresentation F.curve.toBase := inferInstance
  have hcomp : φB ≫ φ0p = φ₀ := by
    rw [hφB, hφ0pDef, hφcanonical, ← Spec.map_comp]
    congr 1
  -- The comparison iso before saturation.
  have hiT : (iF.hom ≫ i.hom) ≫ Limits.pullback.snd π₀ φ0p = F.curve.toBase := by
    calc (iF.hom ≫ i.hom) ≫ Limits.pullback.snd π₀ φ0p
        = iF.hom ≫ (i.hom ≫ Limits.pullback.snd π₀ φ0p) := Category.assoc _ _ _
      _ = iF.hom ≫ P.toBase := by rw [hi]
      _ = F.curve.toBase := hFtoBase
  obtain ⟨eA, heA⟩ :=
    comparison_before_saturation (Spec (.of A₀)) (Spec (.of Ap)) (Spec (.of A)) C₀ π₀ φ0p φB
      φ₀ hcomp F.curve.total F.curve.toBase (iF ≪≫ i) hiT ξ.of.obj.curve.total
      ξ.of.obj.curve.toBase e hebase
  -- Genus saturation: descend `F` to a marked-map object over some `Spec B'`.
  obtain ⟨B', hB', hBB', φ', hφ'can, hφ'ν, ηB, iB, hiBbase, hMarkB, hMapB⟩ :=
    genus_zero_refinement R Y sY n A Ap hAp F hflatF hlfpF φB hφB ξ eA heA
  let ν' : Spec (.of B') ⟶ Spec (.of Ap) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hBB'))
  have hφ'ν' : φ' ≫ ν' = φB := hφ'ν
  have hG : φ' ≫ (ν' ≫ φ0p) = φ₀ := by
    rw [← Category.assoc, hφ'ν', hcomp]
  -- Assembly over the saturated base.
  obtain ⟨e1, he1base, he1mark, he1map, q, hqfste1, hqSnd, eU, hhom, heUbase, heUmark,
    heUmap⟩ :=
    refined_comparison (Spec (.of A₀)) (Spec (.of Ap)) (Spec (.of B')) (Spec (.of A))
      (Spec (.of R)) Y sY n C₀ π₀ φ0p ν' φ' φ₀ sAp (Spec.map (CommRingCat.ofHom (algebraMap R B')))
      F P i hi x₀ hsection x1p h1fst hmarkP f₀ ⟨iF, hFtoBase, hFmark, hFfst⟩ hG ηB iB hiBbase
      hMarkB hMapB (Spec.map (CommRingCat.ofHom (algebraMap R A))) ξ e hebase xU hxUfst hxUsnd
        hex hef
  have hνφ : ν' ≫ φ0p =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_trans hA0p hBB'))) := by
    rw [show ν' = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hBB')) from rfl,
      hφ0pDef, ← Spec.map_comp]
    congr 1
  let Φt : Spec (.of B') ⟶ Spec (.of A₀) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_trans hA0p hBB')))
  have hνφ' : Φt = ν' ≫ φ0p := hνφ.symm
  have hcondΦ : Limits.pullback.fst π₀ Φt ≫ π₀ =
      Limits.pullback.snd π₀ Φt ≫ (ν' ≫ φ0p) := by
    calc Limits.pullback.fst π₀ Φt ≫ π₀
        = Limits.pullback.snd π₀ Φt ≫ Φt := Limits.pullback.condition
      _ = Limits.pullback.snd π₀ Φt ≫ (ν' ≫ φ0p) := by rw [hνφ']
  let lamh : Limits.pullback π₀ Φt ⟶ Limits.pullback π₀ (ν' ≫ φ0p) :=
    Limits.pullback.lift (Limits.pullback.fst π₀ Φt) (Limits.pullback.snd π₀ Φt) hcondΦ
  let lami : Limits.pullback π₀ (ν' ≫ φ0p) ⟶ Limits.pullback π₀ Φt :=
    Limits.pullback.lift (Limits.pullback.fst π₀ (ν' ≫ φ0p)) (Limits.pullback.snd π₀ (ν' ≫ φ0p))
      (by
        calc Limits.pullback.fst π₀ (ν' ≫ φ0p) ≫ π₀
            = Limits.pullback.snd π₀ (ν' ≫ φ0p) ≫ (ν' ≫ φ0p) := Limits.pullback.condition
          _ = Limits.pullback.snd π₀ (ν' ≫ φ0p) ≫ Φt := by rw [hνφ'])
  have hf0 : lamh ≫ Limits.pullback.fst π₀ (ν' ≫ φ0p) = Limits.pullback.fst π₀ Φt :=
    Limits.pullback.lift_fst _ _ _
  have hs0 : lamh ≫ Limits.pullback.snd π₀ (ν' ≫ φ0p) = Limits.pullback.snd π₀ Φt :=
    Limits.pullback.lift_snd _ _ _
  have hf1 : lami ≫ Limits.pullback.fst π₀ Φt = Limits.pullback.fst π₀ (ν' ≫ φ0p) :=
    Limits.pullback.lift_fst _ _ _
  have hs1 : lami ≫ Limits.pullback.snd π₀ Φt = Limits.pullback.snd π₀ (ν' ≫ φ0p) :=
    Limits.pullback.lift_snd _ _ _
  have hhid : lamh ≫ lami = 𝟙 _ := by
    apply Limits.pullback.hom_ext <;>
      simp only [Category.assoc, hf0, hf1, hs0, hs1, Category.id_comp]
  have hihd : lami ≫ lamh = 𝟙 _ := by
    apply Limits.pullback.hom_ext <;>
      simp only [Category.assoc, hf0, hf1, hs0, hs1, Category.id_comp]
  let lam : Limits.pullback π₀ Φt ≅ Limits.pullback π₀ (ν' ≫ φ0p) :=
    { hom := lamh, inv := lami, hom_inv_id := hhid, inv_hom_id := hihd }
  let e1'' : Limits.pullback π₀ Φt ≅ ηB.of.obj.curve.total := lam ≪≫ e1
  have he1base'' : e1''.hom ≫ ηB.of.obj.curve.toBase = Limits.pullback.snd π₀ Φt := by
    calc e1''.hom ≫ ηB.of.obj.curve.toBase
        = (lamh ≫ e1.hom) ≫ ηB.of.obj.curve.toBase := rfl
      _ = lamh ≫ (e1.hom ≫ ηB.of.obj.curve.toBase) := Category.assoc _ _ _
      _ = lamh ≫ Limits.pullback.snd π₀ (ν' ≫ φ0p) := by rw [he1base]
      _ = Limits.pullback.snd π₀ Φt := hs0
  have he1''fst : e1''.inv ≫ Limits.pullback.fst π₀ Φt =
      e1.inv ≫ Limits.pullback.fst π₀ (ν' ≫ φ0p) := by
    calc e1''.inv ≫ Limits.pullback.fst π₀ Φt
        = (e1.inv ≫ lami) ≫ Limits.pullback.fst π₀ Φt := rfl
      _ = e1.inv ≫ (lami ≫ Limits.pullback.fst π₀ Φt) := Category.assoc _ _ _
      _ = e1.inv ≫ Limits.pullback.fst π₀ (ν' ≫ φ0p) := by rw [hf1]
  have hqfste1' : q.hom ≫ Limits.pullback.fst π₀ φ₀ =
      Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫ e1''.inv ≫
        Limits.pullback.fst π₀ Φt := by
    calc q.hom ≫ Limits.pullback.fst π₀ φ₀
        = Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫ e1.inv ≫
            Limits.pullback.fst π₀ (ν' ≫ φ0p) := hqfste1
      _ = Limits.pullback.fst ηB.of.obj.curve.toBase φ' ≫ e1''.inv ≫
            Limits.pullback.fst π₀ Φt := by
          simp only [he1''fst]
  have he1map'' : e1''.hom ≫ (ηB.of.obj.map ≫ Limits.pullback.fst _ _) =
      Limits.pullback.fst π₀ Φt ≫ f₀ := by
    calc e1''.hom ≫ (ηB.of.obj.map ≫ Limits.pullback.fst _ _)
        = (lamh ≫ e1.hom) ≫ (ηB.of.obj.map ≫ Limits.pullback.fst _ _) := rfl
      _ = lamh ≫ (e1.hom ≫ (ηB.of.obj.map ≫ Limits.pullback.fst _ _)) :=
          Category.assoc _ _ _
      _ = lamh ≫ (Limits.pullback.fst π₀ (ν' ≫ φ0p) ≫ f₀) := by rw [he1map]
      _ = (lamh ≫ Limits.pullback.fst π₀ (ν' ≫ φ0p)) ≫ f₀ :=
          (Category.assoc _ _ _).symm
      _ = Limits.pullback.fst π₀ Φt ≫ f₀ := by rw [hf0]
  have he1mark'' : ∀ i, ∃ x₁ : Spec (.of B') ⟶ Limits.pullback π₀ Φt,
      x₁ ≫ Limits.pullback.fst π₀ Φt = Φt ≫ x₀ i ∧
      x₁ ≫ Limits.pullback.snd π₀ Φt = 𝟙 _ ∧
      x₁ ≫ e1''.hom = ηB.of.obj.curve.marking i := by
    intro i
    obtain ⟨x1, hx1fst, hx1snd, hx1e⟩ := he1mark i
    refine ⟨x1 ≫ lami, ?_, ?_, ?_⟩
    · calc (x1 ≫ lami) ≫ Limits.pullback.fst π₀ Φt
          = x1 ≫ (lami ≫ Limits.pullback.fst π₀ Φt) := Category.assoc _ _ _
        _ = x1 ≫ Limits.pullback.fst π₀ (ν' ≫ φ0p) := by rw [hf1]
        _ = (ν' ≫ φ0p) ≫ x₀ i := hx1fst
        _ = Φt ≫ x₀ i := by rw [hνφ']
    · calc (x1 ≫ lami) ≫ Limits.pullback.snd π₀ Φt
          = x1 ≫ (lami ≫ Limits.pullback.snd π₀ Φt) := Category.assoc _ _ _
        _ = x1 ≫ Limits.pullback.snd π₀ (ν' ≫ φ0p) := by rw [hs1]
        _ = 𝟙 _ := hx1snd
    · calc (x1 ≫ lami) ≫ e1''.hom
          = x1 ≫ (lami ≫ (lamh ≫ e1.hom)) := by
            rw [show e1''.hom = lamh ≫ e1.hom from rfl]
            simp only [Category.assoc]
        _ = x1 ≫ ((lami ≫ lamh) ≫ e1.hom) := by rw [Category.assoc]
        _ = x1 ≫ (𝟙 _ ≫ e1.hom) := by rw [hihd]
        _ = x1 ≫ e1.hom := by rw [Category.id_comp]
        _ = ηB.of.obj.curve.marking i := hx1e
  exact ⟨B', hB', le_trans hA0p hBB', φ', hφ'can, by rw [← hνφ]; exact hG, ηB, e1'', he1base'',
    he1mark'', he1map'', q, hqfste1', hqSnd, eU, hhom, heUbase, heUmark, heUmap⟩
