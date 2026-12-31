module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.good_line_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.affine_normalForm_neighborhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.normal_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_line_map
public import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))

/-- The joining line of the two normalized coordinate vectors coming from a normal-form
neighbourhood: `a i = 1`, `a j = 0`, `b i = 0`, `b j = 1`. -/
theorem line_data {A : Type} [CommRing A] [Algebra ℂ A]
    (x y : Fin 6 → A) (i j : Fin 6) (hxi : x i = 1) (d : Aˣ)
    (hd : (d : A) = y j - x j * y i) :
    ∃ l : P1 A ⟶ P5,
      (let b : Fin 6 → A := fun k => (↑d⁻¹ : A) * (y k - y i * x k)
       let a : Fin 6 → A := fun k => x k - x j * b k
       ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
         (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
         (hw : Ideal.span (Set.range fun k =>
           v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤),
         projectiveCoordinatePoint (R := A) v hv ≫ l =
           projectiveCoordinatePoint (R := ℂ)
             (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hw) := by
  have hb_i : (fun k => (↑d⁻¹ : A) * (y k - y i * x k)) i = 0 := by
    show (↑d⁻¹ : A) * (y i - y i * x i) = 0
    rw [hxi, mul_one, sub_self, mul_zero]
  have hb_j : (fun k => (↑d⁻¹ : A) * (y k - y i * x k)) j = 1 := by
    show (↑d⁻¹ : A) * (y j - y i * x j) = 1
    have e1 : y j - y i * x j = (d : A) := by
      rw [show y i * x j = x j * y i from mul_comm _ _]
      exact hd.symm
    rw [e1, Units.inv_mul]
  have ha_i : (fun k => x k - x j * ((↑d⁻¹ : A) * (y k - y i * x k))) i = 1 := by
    show x i - x j * ((↑d⁻¹ : A) * (y i - y i * x i)) = 1
    rw [show y i - y i * x i = 0 from by rw [hxi, mul_one, sub_self], mul_zero, mul_zero,
      hxi, sub_zero]
  have ha_j : (fun k => x k - x j * ((↑d⁻¹ : A) * (y k - y i * x k))) j = 0 := by
    show x j - x j * ((↑d⁻¹ : A) * (y j - y i * x j)) = 0
    have e1 : y j - y i * x j = (d : A) := by
      rw [show y i * x j = x j * y i from mul_comm _ _]
      exact hd.symm
    rw [e1, Units.inv_mul, mul_one, sub_self]
  exact line_exists _ _ i j ha_i ha_j hb_i hb_j

/-- The structure-morphism equation of a good line family pulled back along an affine chart:
the pulled-back structure morphism over `Spec A` over `ℂ` is the spectrum of the algebra map,
as given by the normal-form neighbourhood. -/
theorem chart_hf {T : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of ℂ)}
    (G : GoodLineFamily T s) {A : Type} [CommRing A] [Algebra ℂ A]
    (u : Spec (CommRingCat.of A) ⟶ T)
    (hu_s : u ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) :
    (pullback.fst G.π u ≫ G.f) ≫
        ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
      pullback.snd G.π u ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) :=
  calc (pullback.fst G.π u ≫ G.f) ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
      = pullback.fst G.π u ≫ (G.f ≫ ProjectiveSpace.toBase (Fin 6)
          (Spec (CommRingCat.of ℂ))) := Category.assoc _ _ _
    _ = pullback.fst G.π u ≫ (G.π ≫ s) := by rw [G.hf]
    _ = (pullback.fst G.π u ≫ G.π) ≫ s := (Category.assoc _ _ _).symm
    _ = (pullback.snd G.π u ≫ u) ≫ s := by rw [pullback.condition]
    _ = pullback.snd G.π u ≫ (u ≫ s) := Category.assoc _ _ _
    _ = pullback.snd G.π u ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by rw [hu_s]

/-- The fibre hypothesis of a good line family pulled back along an affine chart. -/
theorem chart_hfib {T : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of ℂ)}
    (G : GoodLineFamily T s) {A : Type} [CommRing A] [Algebra ℂ A]
    (u : Spec (CommRingCat.of A) ⟶ T) :
    ∀ (K : Type) [Field K] (t' : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)),
      ∃ e : pullback (pullback.snd G.π u) t' ≅
          Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
        e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
          pullback.snd (pullback.snd G.π u) t' ∧
        Nonempty
          ((Scheme.Modules.pullback
              (e.inv ≫ pullback.fst (pullback.snd G.π u) t' ≫
                (pullback.fst G.π u ≫ G.f) ≫ (standardProjectiveComparison 5).inv)).obj
            (standardProjectiveO1 5).2.obj ≅
            Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1) := by
  intro K hK t'
  obtain ⟨e₀, he₀, htw₀⟩ := G.hfib K (t' ≫ u)
  let e := pullbackLeftPullbackSndIso G.π u t' ≪≫ e₀
  refine ⟨e, ?_, ?_⟩
  · rw [show e = pullbackLeftPullbackSndIso G.π u t' ≪≫ e₀ from rfl,
      Iso.trans_hom, Category.assoc, he₀, pullbackLeftPullbackSndIso_hom_snd]
  · obtain ⟨eTw⟩ := htw₀
    have h1 : e.inv ≫ pullback.fst (pullback.snd G.π u) t' ≫ pullback.fst G.π u =
        e₀.inv ≫ pullback.fst G.π (t' ≫ u) := by
      calc e.inv ≫ pullback.fst (pullback.snd G.π u) t' ≫ pullback.fst G.π u
          = e₀.inv ≫ (pullbackLeftPullbackSndIso G.π u t').inv ≫
              pullback.fst (pullback.snd G.π u) t' ≫ pullback.fst G.π u := by
            rw [show e.inv = e₀.inv ≫ (pullbackLeftPullbackSndIso G.π u t').inv from
              Iso.trans_inv _ _]
            simp only [Category.assoc]
        _ = e₀.inv ≫ pullback.fst G.π (t' ≫ u) := by
            rw [pullbackLeftPullbackSndIso_inv_fst]
    have e2 : e.inv ≫ pullback.fst (pullback.snd G.π u) t' ≫
          (pullback.fst G.π u ≫ G.f) ≫ (standardProjectiveComparison 5).inv =
        (e.inv ≫ pullback.fst (pullback.snd G.π u) t' ≫ pullback.fst G.π u) ≫ G.f ≫
          (standardProjectiveComparison 5).inv := by
      simp only [Category.assoc]
    have h2 : e.inv ≫ pullback.fst (pullback.snd G.π u) t' ≫
          (pullback.fst G.π u ≫ G.f) ≫ (standardProjectiveComparison 5).inv =
        e₀.inv ≫ pullback.fst G.π (t' ≫ u) ≫ G.f ≫
          (standardProjectiveComparison 5).inv := by
      rw [e2, h1]
      simp only [Category.assoc]
    exact ⟨h2 ▸ eTw⟩

/-- The normal form of a good line family pulled back along an affine normal-form
neighbourhood: it is the joining line of the two evaluated families of generators. -/
theorem chart_normalForm {T : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of ℂ)}
    (G : GoodLineFamily T s) {A : Type} [CommRing A] [Algebra ℂ A]
    (u : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion u]
    (hu_s : u ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (x y : Fin 6 → A) (hx : Ideal.span (Set.range x) = ⊤)
    (hy : Ideal.span (Set.range y) = ⊤) (i j : Fin 6) (hxi : x i = 1)
    (d : Aˣ) (hd : (d : A) = y j - x j * y i)
    (hxu : u ≫ G.w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) x hx)
    (hyu : u ≫ G.w ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) y hy)
    (l : P1 A ⟶ P5)
    (hl : let b : Fin 6 → A := fun k => (↑d⁻¹ : A) * (y k - y i * x k);
      let a : Fin 6 → A := fun k => x k - x j * b k;
      ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B]
        (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
        (hw : Ideal.span (Set.range fun k =>
          v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) = ⊤),
        projectiveCoordinatePoint (R := A) v hv ≫ l =
          projectiveCoordinatePoint (R := ℂ)
            (fun k => v 0 * algebraMap A B (a k) + v 1 * algebraMap A B (b k)) hw) :
    ∃ g : pullback G.π u ≅ P1 A,
      g.hom ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
        pullback.snd G.π u ∧
      pullback.fst G.π u ≫ G.f = g.hom ≫ l := by
  have hproper := G.proper
  have hflat := G.flat
  have hlfp := G.lfp
  haveI : IsProper (pullback.snd G.π u) := by have := hproper; infer_instance
  haveI : Flat (pullback.snd G.π u) := by have := hflat; infer_instance
  haveI : LocallyOfFinitePresentation (pullback.snd G.π u) := by
    have := hlfp; infer_instance
  have keyx : u ≫ G.σ₀ ≫ G.f = projectiveCoordinatePoint (R := ℂ) x hx := by
    rw [← G.hw₀]; exact hxu
  have keyy : u ≫ G.σ₁ ≫ G.f = projectiveCoordinatePoint (R := ℂ) y hy := by
    rw [← G.hw₁]; exact hyu
  have hσ₀comm : (u ≫ G.σ₀) ≫ G.π = 𝟙 (Spec (CommRingCat.of A)) ≫ u := by
    rw [Category.assoc, G.h₀, Category.comp_id, Category.id_comp]
  have hσ₁comm : (u ≫ G.σ₁) ≫ G.π = 𝟙 (Spec (CommRingCat.of A)) ≫ u := by
    rw [Category.assoc, G.h₁, Category.comp_id, Category.id_comp]
  have hσx : pullback.lift (u ≫ G.σ₀) (𝟙 (Spec (CommRingCat.of A))) hσ₀comm ≫
      pullback.fst G.π u ≫ G.f = projectiveCoordinatePoint (R := ℂ) x hx := by
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, keyx]
  have hσy : pullback.lift (u ≫ G.σ₁) (𝟙 (Spec (CommRingCat.of A))) hσ₁comm ≫
      pullback.fst G.π u ≫ G.f = projectiveCoordinatePoint (R := ℂ) y hy := by
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, keyy]
  obtain ⟨g, hgπ, hgf, -, -, -, -⟩ :=
    normalForm (π := pullback.snd G.π u) (f := pullback.fst G.π u ≫ G.f)
      (chart_hf G u hu_s) (chart_hfib G u)
      (pullback.lift (u ≫ G.σ₀) (𝟙 (Spec (CommRingCat.of A))) hσ₀comm)
      (pullback.lift (u ≫ G.σ₁) (𝟙 (Spec (CommRingCat.of A))) hσ₁comm)
      (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
      x y hx hy hσx hσy i j hxi d hd l hl
  exact ⟨g, hgπ, hgf⟩

/-- A morphism from any scheme to the total space of a good line family is determined by its
composition with the structure morphism to the base and with the map to `P^5`: locally on an
affine normal-form neighbourhood the family is the joining line, and morphisms into `P^1 A`
agreeing on the base and on the line are equal. -/
theorem GoodLineFamily.cancel {T Z : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of ℂ)}
    (G : GoodLineFamily T s) (r₁ r₂ : Z ⟶ G.C)
    (hπ : r₁ ≫ G.π = r₂ ≫ G.π) (hf : r₁ ≫ G.f = r₂ ≫ G.f) : r₁ = r₂ := by
  have hw : G.w ≫ structureInc = s :=
    calc G.w ≫ structureInc
        = (G.w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5) ≫
            incidenceToBaseP5 := (Category.assoc _ _ _).symm
      _ = (G.σ₀ ≫ G.f) ≫ incidenceToBaseP5 := by rw [G.hw₀]
      _ = G.σ₀ ≫ (G.π ≫ s) := by rw [Category.assoc, G.hf]
      _ = (G.σ₀ ≫ G.π) ≫ s := (Category.assoc _ _ _).symm
      _ = s := by rw [G.h₀, Category.id_comp]
  refine AlgebraicGeometry.Scheme.hom_ext_of_forall r₁ r₂ fun z0 => ?_
  obtain ⟨A, hA_comm, hA_alg, u, hu, htz, hu_s, ⟨x, y, hx, hy, i, j, hxi, d, hd, hxu, hyu⟩⟩ :=
    exists_affine_normalForm_neighborhood s G.w hw ((r₁ ≫ G.π) z0)
  letI := hA_comm
  letI := hA_alg
  letI := hu
  let U_Z : Z.Opens := (r₁ ≫ G.π) ⁻¹ᵁ u.opensRange
  have hz0 : z0 ∈ U_Z := by
    rw [Scheme.Hom.mem_preimage]
    exact htz
  have hrange : Set.range ⇑(U_Z.ι ≫ r₁ ≫ G.π) ⊆ Set.range ⇑u := by
    rintro z' ⟨z'', rfl⟩
    have hmem : ⇑U_Z.ι z'' ∈ U_Z := by
      have h2 : ⇑U_Z.ι z'' ∈ U_Z.ι.opensRange := ⟨z'', rfl⟩
      rwa [Scheme.Opens.opensRange_ι] at h2
    rw [Scheme.Hom.mem_preimage] at hmem
    exact hmem
  let q_Z : U_Z.toScheme ⟶ Spec (CommRingCat.of A) :=
    IsOpenImmersion.lift (f := u) (g := U_Z.ι ≫ r₁ ≫ G.π) hrange
  have hq : q_Z ≫ u = U_Z.ι ≫ r₁ ≫ G.π := IsOpenImmersion.lift_fac _ _ hrange
  have hq2 : q_Z ≫ u = U_Z.ι ≫ r₂ ≫ G.π := by
    rw [hq, ← hπ]
  let r₁' : U_Z.toScheme ⟶ pullback G.π u :=
    pullback.lift (U_Z.ι ≫ r₁) q_Z (by rw [Category.assoc, hq])
  let r₂' : U_Z.toScheme ⟶ pullback G.π u :=
    pullback.lift (U_Z.ι ≫ r₂) q_Z (by rw [Category.assoc, hq2])
  obtain ⟨l, hl⟩ := line_data x y i j hxi d hd
  obtain ⟨g, hgπ, hgf⟩ := chart_normalForm G u hu_s x y hx hy i j hxi d hd hxu hyu l hl
  have hr₁f : r₁' ≫ pullback.fst G.π u ≫ G.f = r₂' ≫ pullback.fst G.π u ≫ G.f := by
    rw [← Category.assoc, ← Category.assoc,
      show r₁' ≫ pullback.fst G.π u = U_Z.ι ≫ r₁ from pullback.lift_fst _ _ _,
      show r₂' ≫ pullback.fst G.π u = U_Z.ι ≫ r₂ from pullback.lift_fst _ _ _,
      Category.assoc, Category.assoc, hf]
  have hr₁p : r₁' ≫ pullback.snd G.π u = r₂' ≫ pullback.snd G.π u := by
    rw [show r₁' ≫ pullback.snd G.π u = q_Z from pullback.lift_snd _ _ _,
      show r₂' ≫ pullback.snd G.π u = q_Z from pullback.lift_snd _ _ _]
  have hbase : (r₁' ≫ g.hom) ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      (r₂' ≫ g.hom) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
    rw [Category.assoc, Category.assoc, hgπ, hr₁p]
  have hline : (r₁' ≫ g.hom) ≫ l = (r₂' ≫ g.hom) ≫ l := by
    rw [Category.assoc, Category.assoc, ← hgf, hr₁f]
  have hha_i : (fun k => x k - x j * ((↑d⁻¹ : A) * (y k - y i * x k))) i = 1 := by
    show x i - x j * ((↑d⁻¹ : A) * (y i - y i * x i)) = 1
    rw [show y i - y i * x i = 0 from by rw [hxi, mul_one, sub_self], mul_zero, mul_zero,
      hxi, sub_zero]
  have hha_j : (fun k => x k - x j * ((↑d⁻¹ : A) * (y k - y i * x k))) j = 0 := by
    show x j - x j * ((↑d⁻¹ : A) * (y j - y i * x j)) = 0
    have e1 : y j - y i * x j = (d : A) := by
      rw [show y i * x j = x j * y i from mul_comm _ _]
      exact hd.symm
    rw [e1, Units.inv_mul, mul_one, sub_self]
  have hhb_i : (fun k => (↑d⁻¹ : A) * (y k - y i * x k)) i = 0 := by
    show (↑d⁻¹ : A) * (y i - y i * x i) = 0
    rw [hxi, mul_one, sub_self, mul_zero]
  have hhb_j : (fun k => (↑d⁻¹ : A) * (y k - y i * x k)) j = 1 := by
    show (↑d⁻¹ : A) * (y j - y i * x j) = 1
    have e1 : y j - y i * x j = (d : A) := by
      rw [show y i * x j = x j * y i from mul_comm _ _]
      exact hd.symm
    rw [e1, Units.inv_mul]
  have hg'' := line_cancel _ _ i j hha_i hha_j hhb_i hhb_j l hl (r₁' ≫ g.hom) (r₂' ≫ g.hom)
    hbase hline
  have hfin : r₁' = r₂' := by
    have h := congrArg (fun m => m ≫ g.inv) hg''
    simpa [Category.assoc] using h
  refine ⟨U_Z, hz0, ?_⟩
  rw [show U_Z.ι ≫ r₁ = r₁' ≫ pullback.fst G.π u from (pullback.lift_fst _ _ _).symm,
    show U_Z.ι ≫ r₂ = r₂' ≫ pullback.fst G.π u from (pullback.lift_fst _ _ _).symm, hfin]

/-- The glued morphism between two good line families over the same base with the same
evaluation morphism: the per-chart isomorphisms from the normal form agree on overlaps by
`GoodLineFamily.cancel` and glue over the cover pulled back from the base. -/
theorem GoodLineFamily.glueTo {T : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of ℂ)}
    (G G' : GoodLineFamily T s) (hw : G.w = G'.w) :
    ∃ φ : G.C ⟶ G'.C,
      φ ≫ G'.π = G.π ∧ φ ≫ G'.f = G.f ∧
      G.σ₀ ≫ φ = G'.σ₀ ∧ G.σ₁ ≫ φ = G'.σ₁ := by
  classical
  have hwT : G.w ≫ structureInc = s :=
    calc G.w ≫ structureInc
        = (G.w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5) ≫
            incidenceToBaseP5 := (Category.assoc _ _ _).symm
      _ = (G.σ₀ ≫ G.f) ≫ incidenceToBaseP5 := by rw [G.hw₀]
      _ = G.σ₀ ≫ (G.π ≫ s) := by rw [Category.assoc, G.hf]
      _ = (G.σ₀ ≫ G.π) ≫ s := (Category.assoc _ _ _).symm
      _ = s := by rw [G.h₀, Category.id_comp]
  have hex := fun t : T => exists_affine_normalForm_neighborhood s G.w hwT t
  choose A hA_comm hA_alg u hu ht hu_s x y hx hy i j hxi d hd hxu hyu using hex
  letI : ∀ t, CommRing (A t) := hA_comm
  letI : ∀ t, Algebra ℂ (A t) := hA_alg
  letI : ∀ t, IsOpenImmersion (u t) := hu
  have hxu' : ∀ t, u t ≫ G'.w ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) (x t) (hx t) := fun t => by
    rw [← hw]; exact hxu t
  have hyu' : ∀ t, u t ≫ G'.w ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) (y t) (hy t) := fun t => by
    rw [← hw]; exact hyu t
  have hl := fun t => line_data (x t) (y t) (i t) (j t) (hxi t) (d t) (hd t)
  choose l hl using hl
  have hGnorm : ∀ t, ∃ g : pullback G.π (u t) ≅ P1 (A t),
      g.hom ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of (A t))) =
        pullback.snd G.π (u t) ∧
      pullback.fst G.π (u t) ≫ G.f = g.hom ≫ l t :=
    fun t => chart_normalForm G (u t) (hu_s t) (x t) (y t) (hx t) (hy t) (i t) (j t)
      (hxi t) (d t) (hd t) (hxu t) (hyu t) (l t) (hl t)
  choose g hgπ hgf using hGnorm
  have hG'norm : ∀ t, ∃ g : pullback G'.π (u t) ≅ P1 (A t),
      g.hom ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of (A t))) =
        pullback.snd G'.π (u t) ∧
      pullback.fst G'.π (u t) ≫ G'.f = g.hom ≫ l t :=
    fun t => chart_normalForm G' (u t) (hu_s t) (x t) (y t) (hx t) (hy t) (i t) (j t)
      (hxi t) (d t) (hd t) (hxu' t) (hyu' t) (l t) (hl t)
  choose g' hg'π hg'f using hG'norm
  let 𝒰 : T.OpenCover := Scheme.Cover.mkOfCovers T (fun t => Spec (CommRingCat.of (A t)))
    (fun t => u t) (fun x₀ => ⟨x₀, ht x₀⟩) (fun t => hu t)
  have hcovers : ∀ y : G.C, ∃ t z, pullback.fst G.π (u t) z = y := by
    intro y
    obtain ⟨a, ha⟩ := ht (G.π y)
    have hy' : y ∈ Set.range (pullback.fst G.π (u (G.π y))) := by
      rw [AlgebraicGeometry.IsOpenImmersion.range_pullbackFst (u (G.π y)) G.π]
      exact AlgebraicGeometry.Scheme.Hom.mem_opensRange.mpr ⟨a, ha⟩
    obtain ⟨z, hz⟩ := hy'
    exact ⟨G.π y, z, hz⟩
  let 𝒱 : G.C.OpenCover := Scheme.Cover.mkOfCovers T (fun t => pullback G.π (u t))
    (fun t => pullback.fst G.π (u t)) hcovers (fun t => inferInstance)
  let φ_t : ∀ t, pullback G.π (u t) ⟶ G'.C := fun t =>
    (g t).hom ≫ (g' t).inv ≫ pullback.fst G'.π (u t)
  have hφt_π : ∀ (t : T), φ_t t ≫ G'.π = pullback.fst G.π (u t) ≫ G.π := by
    intro t
    have h1 : (g' t).inv ≫ pullback.snd G'.π (u t) =
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of (A t))) := by
      rw [← hg'π t, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    calc φ_t t ≫ G'.π
        = (g t).hom ≫ (g' t).inv ≫ (pullback.fst G'.π (u t) ≫ G'.π) := by
            show ((g t).hom ≫ (g' t).inv ≫ pullback.fst G'.π (u t)) ≫ G'.π = _
            simp only [Category.assoc]
      _ = (g t).hom ≫ (g' t).inv ≫ (pullback.snd G'.π (u t) ≫ u t) := by
            rw [pullback.condition]
      _ = (g t).hom ≫ ((g' t).inv ≫ pullback.snd G'.π (u t)) ≫ u t := by
            simp only [Category.assoc]
      _ = (g t).hom ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of (A t))) ≫ u t := by
            rw [h1]
      _ = pullback.snd G.π (u t) ≫ u t := by rw [← Category.assoc, hgπ t]
      _ = pullback.fst G.π (u t) ≫ G.π := by rw [← pullback.condition]
  have hφt_f : ∀ (t : T), φ_t t ≫ G'.f = pullback.fst G.π (u t) ≫ G.f := by
    intro t
    have h1 : (g' t).inv ≫ (pullback.fst G'.π (u t) ≫ G'.f) = l t := by
      rw [hg'f t, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    calc φ_t t ≫ G'.f
        = (g t).hom ≫ (g' t).inv ≫ (pullback.fst G'.π (u t) ≫ G'.f) := by
            show ((g t).hom ≫ (g' t).inv ≫ pullback.fst G'.π (u t)) ≫ G'.f = _
            simp only [Category.assoc]
      _ = (g t).hom ≫ l t := by rw [h1]
      _ = pullback.fst G.π (u t) ≫ G.f := (hgf t).symm
  have hφ_compat : ∀ (i j : T),
      pullback.fst (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ φ_t i =
        pullback.snd (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ φ_t j := by
    intro i j
    apply GoodLineFamily.cancel (G := G')
    · calc (pullback.fst (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ φ_t i) ≫ G'.π
          = pullback.fst (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ (φ_t i ≫ G'.π) := by
              rw [Category.assoc]
        _ = pullback.fst (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ (pullback.fst G.π (u i) ≫ G.π) := by rw [hφt_π]
        _ = (pullback.fst (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ pullback.fst G.π (u i)) ≫ G.π := (Category.assoc _ _ _).symm
        _ = (pullback.snd (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ pullback.fst G.π (u j)) ≫ G.π := by rw [pullback.condition]
        _ = pullback.snd (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ (pullback.fst G.π (u j) ≫ G.π) := Category.assoc _ _ _
        _ = pullback.snd (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ (φ_t j ≫ G'.π) := by rw [hφt_π]
        _ = (pullback.snd (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ φ_t j) ≫ G'.π := by
              rw [← Category.assoc]
    · calc (pullback.fst (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ φ_t i) ≫ G'.f
          = pullback.fst (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ (φ_t i ≫ G'.f) := by
              rw [Category.assoc]
        _ = pullback.fst (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ (pullback.fst G.π (u i) ≫ G.f) := by rw [hφt_f]
        _ = (pullback.fst (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ pullback.fst G.π (u i)) ≫ G.f := (Category.assoc _ _ _).symm
        _ = (pullback.snd (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ pullback.fst G.π (u j)) ≫ G.f := by rw [pullback.condition]
        _ = pullback.snd (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ (pullback.fst G.π (u j) ≫ G.f) := Category.assoc _ _ _
        _ = pullback.snd (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ (φ_t j ≫ G'.f) := by rw [hφt_f]
        _ = (pullback.snd (pullback.fst G.π (u i)) (pullback.fst G.π (u j)) ≫ φ_t j) ≫ G'.f := by
              rw [← Category.assoc]
  have hgluπ : ∀ (t : T),
      pullback.fst G.π (u t) ≫ (𝒱.glueMorphisms φ_t hφ_compat) ≫ G'.π =
        pullback.fst G.π (u t) ≫ G.π := fun t => by
    have hπ' : pullback.fst G.π (u t) ≫ 𝒱.glueMorphisms φ_t hφ_compat = φ_t t :=
      Scheme.Cover.ι_glueMorphisms 𝒱 φ_t hφ_compat t
    rw [← Category.assoc, hπ', hφt_π t]
  have hφπ : (𝒱.glueMorphisms φ_t hφ_compat) ≫ G'.π = G.π :=
    Scheme.Cover.hom_ext 𝒱 _ _ hgluπ
  have hgluf : ∀ (t : T),
      pullback.fst G.π (u t) ≫ (𝒱.glueMorphisms φ_t hφ_compat) ≫ G'.f =
        pullback.fst G.π (u t) ≫ G.f := fun t => by
    have hf' : pullback.fst G.π (u t) ≫ 𝒱.glueMorphisms φ_t hφ_compat = φ_t t :=
      Scheme.Cover.ι_glueMorphisms 𝒱 φ_t hφ_compat t
    rw [← Category.assoc, hf', hφt_f t]
  have hφf : (𝒱.glueMorphisms φ_t hφ_compat) ≫ G'.f = G.f :=
    Scheme.Cover.hom_ext 𝒱 _ _ hgluf
  have hσ₀ : G.σ₀ ≫ 𝒱.glueMorphisms φ_t hφ_compat = G'.σ₀ := by
    refine Scheme.Cover.hom_ext 𝒰 _ _ (fun t : T => ?_)
    show u t ≫ G.σ₀ ≫ 𝒱.glueMorphisms φ_t hφ_compat = u t ≫ G'.σ₀
    apply GoodLineFamily.cancel (G := G')
    · calc (u t ≫ G.σ₀ ≫ 𝒱.glueMorphisms φ_t hφ_compat) ≫ G'.π
          = u t ≫ G.σ₀ ≫ ((𝒱.glueMorphisms φ_t hφ_compat) ≫ G'.π) := by
              simp only [Category.assoc]
        _ = u t ≫ G.σ₀ ≫ G.π := by rw [hφπ]
        _ = u t := by rw [G.h₀, Category.comp_id]
        _ = (u t ≫ G'.σ₀) ≫ G'.π := by rw [Category.assoc, G'.h₀, Category.comp_id]
    · calc (u t ≫ G.σ₀ ≫ 𝒱.glueMorphisms φ_t hφ_compat) ≫ G'.f
          = u t ≫ G.σ₀ ≫ ((𝒱.glueMorphisms φ_t hφ_compat) ≫ G'.f) := by
              simp only [Category.assoc]
        _ = u t ≫ G.σ₀ ≫ G.f := by rw [hφf]
        _ = projectiveCoordinatePoint (R := ℂ) (x t) (hx t) := by
              rw [← G.hw₀]; exact hxu t
        _ = u t ≫ G'.σ₀ ≫ G'.f := by rw [← G'.hw₀]; exact (hxu' t).symm
  have hσ₁ : G.σ₁ ≫ 𝒱.glueMorphisms φ_t hφ_compat = G'.σ₁ := by
    refine Scheme.Cover.hom_ext 𝒰 _ _ (fun t : T => ?_)
    show u t ≫ G.σ₁ ≫ 𝒱.glueMorphisms φ_t hφ_compat = u t ≫ G'.σ₁
    apply GoodLineFamily.cancel (G := G')
    · calc (u t ≫ G.σ₁ ≫ 𝒱.glueMorphisms φ_t hφ_compat) ≫ G'.π
          = u t ≫ G.σ₁ ≫ ((𝒱.glueMorphisms φ_t hφ_compat) ≫ G'.π) := by
              simp only [Category.assoc]
        _ = u t ≫ G.σ₁ ≫ G.π := by rw [hφπ]
        _ = u t := by rw [G.h₁, Category.comp_id]
        _ = (u t ≫ G'.σ₁) ≫ G'.π := by rw [Category.assoc, G'.h₁, Category.comp_id]
    · calc (u t ≫ G.σ₁ ≫ 𝒱.glueMorphisms φ_t hφ_compat) ≫ G'.f
          = u t ≫ G.σ₁ ≫ ((𝒱.glueMorphisms φ_t hφ_compat) ≫ G'.f) := by
              simp only [Category.assoc]
        _ = u t ≫ G.σ₁ ≫ G.f := by rw [hφf]
        _ = projectiveCoordinatePoint (R := ℂ) (y t) (hy t) := by
              rw [← G.hw₁]; exact hyu t
        _ = u t ≫ G'.σ₁ ≫ G'.f := by rw [← G'.hw₁]; exact (hyu' t).symm
  exact ⟨𝒱.glueMorphisms φ_t hφ_compat, hφπ, hφf, hσ₀, hσ₁⟩

/-- Two good line families over the same base with the same evaluation morphism into the
complement of the diagonal in `P^5 × P^5` are isomorphic: on a common affine normal-form
neighbourhood both are the joining line of the two evaluations, and the local isomorphisms glue
over the cover pulled back from `T`. The same glued isomorphism is the identity when the two
families agree. -/
theorem GoodLineFamily.iso_of_same_eval {T : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of ℂ)}
    (G G' : GoodLineFamily T s) (hw : G.w = G'.w) :
    ∃ φ : G.C ≅ G'.C,
      φ.hom ≫ G'.π = G.π ∧ φ.hom ≫ G'.f = G.f ∧
      G.σ₀ ≫ φ.hom = G'.σ₀ ∧ G.σ₁ ≫ φ.hom = G'.σ₁ := by
  classical
  obtain ⟨φ, hφπ, hφf, hσ₀, hσ₁⟩ := GoodLineFamily.glueTo G G' hw
  obtain ⟨ψ, hψπ, hψf, -, -⟩ := GoodLineFamily.glueTo G' G hw.symm
  have hφψ : φ ≫ ψ = 𝟙 G.C := by
    apply GoodLineFamily.cancel (G := G)
    · calc (φ ≫ ψ) ≫ G.π = φ ≫ (ψ ≫ G.π) := by rw [Category.assoc]
        _ = φ ≫ G'.π := by rw [hψπ]
        _ = G.π := hφπ
        _ = 𝟙 G.C ≫ G.π := (Category.id_comp G.π).symm
    · calc (φ ≫ ψ) ≫ G.f = φ ≫ (ψ ≫ G.f) := by rw [Category.assoc]
        _ = φ ≫ G'.f := by rw [hψf]
        _ = G.f := hφf
        _ = 𝟙 G.C ≫ G.f := (Category.id_comp G.f).symm
  have hψφ : ψ ≫ φ = 𝟙 G'.C := by
    apply GoodLineFamily.cancel (G := G')
    · calc (ψ ≫ φ) ≫ G'.π = ψ ≫ (φ ≫ G'.π) := by rw [Category.assoc]
        _ = ψ ≫ G.π := by rw [hφπ]
        _ = G'.π := hψπ
        _ = 𝟙 G'.C ≫ G'.π := (Category.id_comp G'.π).symm
    · calc (ψ ≫ φ) ≫ G'.f = ψ ≫ (φ ≫ G'.f) := by rw [Category.assoc]
        _ = ψ ≫ G.f := by rw [hφf]
        _ = G'.f := hψf
        _ = 𝟙 G'.C ≫ G'.f := (Category.id_comp G'.f).symm
  exact ⟨⟨φ, ψ, hφψ, hψφ⟩, hφπ, hφf, hσ₀, hσ₁⟩

end HodgeAtoms

