module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_chart_family
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.common_etale_refinement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.etale_covers
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Ground" => Spec (CommRingCat.of ℂ)

/-- Uniqueness in the terminal chart identifies the two factorizations
coming from a refinement on the ambient stack. -/
theorem terminal_arrow_overlap_factor {D Z : StackInGroupoids.{0}}
    (ι : StackInGroupoids.Hom D Z)
    {v y w u u₀ : D.toSchPseudofunctor.CoGrothendieck}
    {x P T T₀ : Z.toSchPseudofunctor.CoGrothendieck}
    (A : (map ι).obj u ⟶ T) (hA : Nonempty (IsTerminal (CostructuredArrow.mk A)))
    (K : (map ι).obj u₀ ⟶ T₀)
    (j : v ⟶ y) (f : y ⟶ w) (g : w ⟶ u) (d : v ⟶ u₀) (l : u₀ ⟶ u)
    (s : (map ι).obj v ⟶ T₀) (k : T₀ ⟶ P) (r : P ⟶ T)
    (t : (map ι).obj y ⟶ x) (a : x ⟶ (map ι).obj w) (b : x ⟶ P)
    (hd : (map ι).map d ≫ K = s) (hl : (map ι).map l ≫ A = K ≫ k ≫ r)
    (hs : s ≫ k = (map ι).map j ≫ t ≫ b)
    (hb : b ≫ r = a ≫ (map ι).map g ≫ A) (ht : t ≫ a = (map ι).map f) :
    (j ≫ f) ≫ g = d ≫ l := by
  refine ((terminal_arrow_iff A).1 hA v ((map ι).map ((j ≫ f) ≫ g) ≫ A)).unique rfl ?_
  rw [CategoryTheory.Functor.map_comp, Category.assoc, hl, ← Category.assoc, hd,
    ← Category.assoc, hs, Category.assoc, Category.assoc, hb, ← Category.assoc t, ht,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]

/-- On an overlap of nodal charts, both given arrows factor locally through
a single affine nodal chart, with equality of the arrows of test points. -/
theorem AffineNodalComparisonChart.exists_common_refinement
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    {ambient other : GWSmoothingAmbient π}
    {e : StackOver.Hom (StackOver.twoFibreProduct ambient.toTotal ambient.inc)
      (StackOver.twoFibreProduct other.toTotal other.inc)}
    {T_Y : Over Ground} {t_Y : StackOver.Hom (schemeOverStack T_Y) ambient.total}
    {U_Y : Scheme.{0}} {i_Y : U_Y ⟶ T_Y.left}
    {j_Y : StackInGroupoids.Hom (schemeStack U_Y) ambient.nodes.X}
    {T_Y' : Over Ground} {t_Y' : StackOver.Hom (schemeOverStack T_Y') other.total}
    {U_Y' : Scheme.{0}} {i_Y' : U_Y' ⟶ T_Y'.left}
    {j_Y' : StackInGroupoids.Hom (schemeStack U_Y') other.nodes.X}
    (hC : IsDeligneMumford C.X)
    (A B : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y')
    (w : (StackOver.twoFibreProduct ambient.toTotal ambient.inc).X.toSchPseudofunctor.CoGrothendieck)
    (g : w ⟶ schemePointObject A.j) (g' : w ⟶ schemePointObject B.j) (p : w.base) :
    ∃ (v : (StackOver.twoFibreProduct ambient.toTotal ambient.inc).X.toSchPseudofunctor.CoGrothendieck)
      (f : v ⟶ w)
      (K : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y')
      (d : v ⟶ schemePointObject K.j) (l : schemePointObject K.j ⟶ schemePointObject A.j)
      (l' : schemePointObject K.j ⟶ schemePointObject B.j),
      Etale f.base ∧ p ∈ Set.range f.base ∧ f ≫ g = d ≫ l ∧ f ≫ g' = d ≫ l' := by
  let ι : StackInGroupoids.Hom (StackOver.twoFibreProduct ambient.toTotal ambient.inc).X C.X :=
    (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left
  let F := map ι
  obtain ⟨P, r, r', y, a, b, hr, _, ha, has, hb, hb'⟩ :=
    exists_common_etale_refinement hC A.t.left A.tEtale B.t.left B.tEtale
      (F.map g ≫ A.arrow) (F.map g' ≫ B.arrow)
  let w₁ := domainCartesianLift w.fiber a.base
  let f₁ : w₁ ⟶ w := cartesianLift w.fiber a.base
  obtain ⟨t, _, ht⟩ := StackBigFlatSite.factor_over C.X.toSchPseudofunctor C.X.isGroupoid
    (F.map f₁) a (𝟙 _) (Category.id_comp _)
  obtain ⟨q, hq⟩ := has.1 p
  obtain ⟨_, ⟨U₀, hU, rfl⟩, hqU, _⟩ := P.base.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((t ≫ b).base q)) isOpen_univ
  let U : P.base.Opens := U₀
  have : IsAffine U.toScheme := hU
  let r₀ : P.base ⟶ A.V.left := r.base
  have : Etale r₀ := hr
  have : Etale (U.ι ≫ r₀) := Etale.etale_comp U.ι r₀
  obtain ⟨K, _, hK, hK'⟩ := A.exists_refine (U.ι ≫ r₀)
  obtain ⟨_, z, hz, _⟩ := hK' hK
  obtain ⟨k, hk, _⟩ := StackBigFlatSite.factor_over C.X.toSchPseudofunctor C.X.isGroupoid
    z r (eqToHom hK ≫ U.ι) ((Category.assoc _ _ _).trans hz.symm)
  let O : w₁.base.Opens := (t ≫ b).base ⁻¹ᵁ U
  let v := domainCartesianLift w₁.fiber O.ι
  let j : v ⟶ w₁ := cartesianLift w₁.fiber O.ι
  have hsub : Set.range (O.ι ≫ (t ≫ b).base) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨(t ≫ b).base x.1, x.2⟩, rfl⟩
  let u := IsOpenImmersion.lift U.ι (O.ι ≫ (t ≫ b).base) hsub
  have hu : u ≫ U.ι = O.ι ≫ (t ≫ b).base := IsOpenImmersion.lift_fac _ _ _
  have hu' : (u ≫ eqToHom hK.symm) ≫ k.base = (F.map j ≫ t ≫ b).base := by
    erw [hk, Category.assoc, ← Category.assoc (eqToHom hK.symm), eqToHom_trans,
      eqToHom_refl, Category.id_comp]
    exact hu
  obtain ⟨s, _, hs⟩ := StackBigFlatSite.factor_over C.X.toSchPseudofunctor C.X.isGroupoid
    (F.map j ≫ t ≫ b) k _ hu'
  obtain ⟨d, hd, _⟩ := (terminal_arrow_iff K.arrow).1 K.cartesian v s
  obtain ⟨l, hl, _⟩ := (terminal_arrow_iff A.arrow).1 A.cartesian _ (K.arrow ≫ k ≫ r)
  obtain ⟨l', hl', _⟩ := (terminal_arrow_iff B.arrow).1 B.cartesian _ (K.arrow ≫ k ≫ r')
  have hf : Etale (j ≫ f₁).base := by
    change Etale (O.ι ≫ a.base)
    have : Etale a.base := ha
    exact Etale.etale_comp O.ι a.base
  refine ⟨v, j ≫ f₁, K, d, l, l', hf, ⟨⟨q, hqU⟩, hq⟩, ?_, ?_⟩
  · exact terminal_arrow_overlap_factor ι A.arrow A.cartesian K.arrow j f₁ g d l s k r t a b
      hd hl hs hb ht
  · exact terminal_arrow_overlap_factor ι B.arrow B.cartesian K.arrow j f₁ g' d l' s k r' t a b
      hd hl' hs hb' ht

end HodgeAtoms.Stack
