module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import Mathlib.AlgebraicGeometry.Birational.Birational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.overlap_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.stable_image_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The source of a geometric quotient is nonempty. -/
theorem nonempty_of_geometricQuotient
    {V : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)] (U : V.Opens)
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {Q : Scheme.{0}} (q : Q ⟶ 𝐒) (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk q)
    (geo : (quotients v normal).2.2.1 U stable q pi) : (U : Set V).Nonempty := by
  obtain ⟨hQ, -, hlft, -, -, -, hfib, -⟩ := (quotients_geometric_iff v normal U stable q pi).1 geo
  have : JacobsonSpace Q := LocallyOfFiniteType.jacobsonSpace q
  have : Nonempty Q := inferInstance
  obtain ⟨y, -, hy⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set Q)) Set.univ_nonempty
    isOpen_univ.isLocallyClosed
  obtain ⟨x, -, -⟩ := hfib ⟨y, hy⟩
  exact ⟨x.val.val, x.val.property⟩

/-- Two geometric quotients of stable opens are related by a partial isomorphism which is the
identity on the overlap, and which lies over any separated base receiving both. -/
theorem exists_partialIso_of_geometricQuotients
    {V X : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)] (U₁ U₂ : V.Opens)
    (stable₁ : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U₁ → (u • x).val ∈ U₁)
    (stable₂ : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U₂ → (u • x).val ∈ U₂)
    {Q₁ Q₂ : Scheme.{0}} (q₁ : Q₁ ⟶ 𝐒) (q₂ : Q₂ ⟶ 𝐒)
    (pi₁ : Over.mk (U₁.ι ≫ v) ⟶ Over.mk q₁) (pi₂ : Over.mk (U₂.ι ≫ v) ⟶ Over.mk q₂)
    (geo₁ : (quotients v normal).2.2.1 U₁ stable₁ q₁ pi₁)
    (geo₂ : (quotients v normal).2.2.1 U₂ stable₂ q₂ pi₂)
    (g : V ⟶ X) (x : X ⟶ 𝐒) [IsSeparated x] (w₁ : Q₁ ⟶ X) (w₂ : Q₂ ⟶ X)
    (h₁ : pi₁.left ≫ w₁ = U₁.ι ≫ g) (h₂ : pi₂.left ≫ w₂ = U₂.ι ≫ g) :
    ∃ f : Q₁.PartialIso Q₂, f.IsOver w₁ w₂ ∧
      ∃ h : Set.range (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ pi₁.left) =
          Set.range f.source.ι,
        Set.range (V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ pi₂.left) = Set.range f.target.ι ∧
        IsOpenImmersion.lift f.source.ι (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ pi₁.left)
            (le_of_eq h) ≫ f.iso.hom ≫ f.target.ι =
          V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ pi₂.left := by
  have hne₁ := nonempty_of_geometricQuotient v normal U₁ stable₁ q₁ pi₁ geo₁
  have hne₂ := nonempty_of_geometricQuotient v normal U₂ stable₂ q₂ pi₂ geo₂
  have hopen₁ := geometricQuotient_stable_image_isOpen v normal U₁ stable₁ q₁ pi₁ geo₁ U₂ stable₂
  have hopen₂ := geometricQuotient_stable_image_isOpen v normal U₂ stable₂ q₂ pi₂ geo₂ U₁ stable₁
  let O₁ : Q₁.Opens := ⟨pi₁.left '' {z : U₁.toScheme | z.val ∈ U₂}, hopen₁⟩
  let O₂ : Q₂.Opens := ⟨pi₂.left '' {z : U₂.toScheme | z.val ∈ U₁}, hopen₂⟩
  have hf₁ : Set.range (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ pi₁.left) ⊆
      Set.range O₁.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨V.homOfLE inf_le_left z,
      (congrArg (· ∈ U₂) (V.homOfLE_apply (inf_le_left : U₁ ⊓ U₂ ≤ U₁) z)).mpr z.2.2, rfl⟩
  have hf₂ : Set.range (V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ pi₂.left) ⊆
      Set.range O₂.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨V.homOfLE inf_le_right z,
      (congrArg (· ∈ U₁) (V.homOfLE_apply (inf_le_right : U₁ ⊓ U₂ ≤ U₂) z)).mpr z.2.1, rfl⟩
  let r₁ := IsOpenImmersion.lift O₁.ι _ hf₁
  let r₂ := IsOpenImmersion.lift O₂.ι _ hf₂
  have hr₁ : r₁ ≫ O₁.ι = V.homOfLE inf_le_left ≫ pi₁.left := IsOpenImmersion.lift_fac _ _ _
  have hr₂ : r₂ ≫ O₂.ι = V.homOfLE inf_le_right ≫ pi₂.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨θ, hθ⟩ := exists_overlap_iso v normal U₁ U₂ stable₁ stable₂ q₁ q₂ pi₁ pi₂ geo₁ geo₂
    O₁ rfl O₂ rfl r₁ hr₁ r₂ hr₂
  have hsurj₁ : Function.Surjective r₁ := by
    rintro ⟨_, ⟨u, hu, rfl⟩⟩
    let z : (U₁ ⊓ U₂).toScheme := ⟨u.val, ⟨u.property, hu⟩⟩
    have hz : O₁.ι (r₁ z) = pi₁.left (V.homOfLE inf_le_left z) :=
      congrArg (fun k : (U₁ ⊓ U₂).toScheme ⟶ Q₁ => k z) hr₁
    exact ⟨z, O₁.ι.isOpenEmbedding.injective
      (hz.trans (congrArg pi₁.left (Subtype.ext (V.homOfLE_apply _ _))))⟩
  have hsurj₂ : Function.Surjective r₂ := by
    rintro ⟨_, ⟨u, hu, rfl⟩⟩
    let z : (U₁ ⊓ U₂).toScheme := ⟨u.val, ⟨hu, u.property⟩⟩
    have hz : O₂.ι (r₂ z) = pi₂.left (V.homOfLE inf_le_right z) :=
      congrArg (fun k : (U₁ ⊓ U₂).toScheme ⟶ Q₂ => k z) hr₂
    exact ⟨z, O₂.ι.isOpenEmbedding.injective
      (hz.trans (congrArg pi₂.left (Subtype.ext (V.homOfLE_apply _ _))))⟩
  have hrange : ∀ {Q : Scheme.{0}} (O : Q.Opens) (r : (U₁ ⊓ U₂).toScheme ⟶ O.toScheme),
      Function.Surjective r → Set.range (r ≫ O.ι) = Set.range O.ι := by
    intro Q O r hr
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hr.range_eq, Set.image_univ]
  have h1 : Set.range (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ pi₁.left) = Set.range O₁.ι :=
    hr₁ ▸ hrange O₁ r₁ hsurj₁
  have h2 : Set.range (V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ pi₂.left) = Set.range O₂.ι :=
    hr₂ ▸ hrange O₂ r₂ hsurj₂
  have hQ₁ : IsIntegral Q₁ := geo₁.1
  have hQ₂ : IsIntegral Q₂ := geo₂.1
  obtain ⟨z₀, hz₀⟩ : Nonempty (U₁ ⊓ U₂).toScheme := by
    obtain ⟨a, ha⟩ := hne₁
    obtain ⟨b, hb⟩ := hne₂
    obtain ⟨z, hz⟩ := nonempty_preirreducible_inter U₁.isOpen U₂.isOpen ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨⟨z, hz⟩⟩
  have hd₁ : Dense (O₁ : Set Q₁) := O₁.isOpen.dense ⟨_, (r₁ ⟨z₀, hz₀⟩).property⟩
  have hd₂ : Dense (O₂ : Set Q₂) := O₂.isOpen.dense ⟨_, (r₂ ⟨z₀, hz₀⟩).property⟩
  let e : O₁.toScheme ≅ O₂.toScheme := (Over.forget 𝐒).mapIso θ
  have h4 : r₁ ≫ e.hom = r₂ := hθ
  have hsq : e.hom ≫ O₂.ι ≫ w₂ = O₁.ι ≫ w₁ := by
    have hdom : IsDominant r₁ := ⟨hsurj₁.denseRange⟩
    have hsep : X.IsSeparated := by
      have h3 : IsSeparated (x ≫ terminal.from 𝐒) := inferInstance
      exact ⟨by rwa [Subsingleton.elim (terminal.from X) (x ≫ terminal.from _)]⟩
    refine ext_of_isDominant r₁ ?_
    have h5 : (V.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂) ≫ pi₂.left) ≫ w₂ =
        (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ pi₁.left) ≫ w₁ := by
      rw [Category.assoc, Category.assoc, h₁, h₂, ← Category.assoc, ← Category.assoc,
        V.homOfLE_ι, V.homOfLE_ι]
    calc r₁ ≫ e.hom ≫ O₂.ι ≫ w₂ = ((r₁ ≫ e.hom) ≫ O₂.ι) ≫ w₂ := by
          simp only [Category.assoc]
      _ = (r₂ ≫ O₂.ι) ≫ w₂ := by rw [h4]
      _ = (r₁ ≫ O₁.ι) ≫ w₁ := by rw [hr₁, hr₂]; exact h5
      _ = r₁ ≫ O₁.ι ≫ w₁ := Category.assoc _ _ _
  refine ⟨⟨O₁, hd₁, O₂, hd₂, e⟩, hsq, h1, h2, ?_⟩
  have h3 : IsOpenImmersion.lift O₁.ι (V.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁) ≫ pi₁.left)
      (le_of_eq h1) = r₁ := by
    rw [← cancel_mono O₁.ι, IsOpenImmersion.lift_fac]
  change IsOpenImmersion.lift O₁.ι _ (le_of_eq h1) ≫ e.hom ≫ O₂.ι = _
  rw [h3, ← Category.assoc, h4, hr₂]

end

end HodgeAtoms
