module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_component_scalar
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.char_unit_hom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.monomial_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "I₁" => ULift.{0} (Fin 1)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ I₁
local notation "G" => splitTorusOver Ground I₁
local notation "ρ" => splitTorusOverSpecIso ℂ I₁
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ I₁) κ
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)

/-- Read the transported character in the monomial coordinates of the split torus. -/
theorem bigJFixed_loop_monomial (σ : Torus ⟶ Torus) (a : I₁ →₀ ℤ) (κ : Fin 1 →₀ ℤ)
    (ha : σ ≫ ch a = ch up[κ]) {S : Scheme.{0}} (z : S ⟶ (G).X.left)
    (U : Over Ground) (e : U.left = S) (g : U ⟶ (Torus).X)
    (hg : eqToHom e.symm ≫ g.left = z ≫ ((ρ).hom.hom.hom ≫ σ.hom.hom).left) :
    (eqToHom e.symm).appTop.hom (charUnit (ρ).symm a (𝟙 U ≫ g)).val =
      (Scheme.Γ.map z.op) (splitTorusMonomial Ground κ) := by
  subst S
  rw [eqToHom_refl,Category.id_comp] at hg
  let w : Over.mk (z ≫ (G).X.hom) ⟶ (G).X := Over.homMk z
  let x := w ≫ (ρ).hom.hom.hom
  have hx : x ≫ (ρ).symm.hom.hom.hom = w := by
    have h : (ρ).hom.hom.hom ≫ (ρ).inv.hom.hom = 𝟙 _ :=
      congrArg (fun f => f.hom.hom) (ρ).hom_inv_id
    unfold x
    rw [Category.assoc,Iso.symm_hom,h,Category.comp_id]
  have h := charUnit_comp_groupHom σ a up[κ] ha x
  have hk : (fun i : Fin 1 => up[κ] ⟨i⟩) = κ := by
    funext i
    exact Finsupp.embDomain_apply_self _ κ i
  rw [eqToHom_refl,Scheme.Hom.id_appTop,Category.id_comp]
  change (charUnit (ρ).symm a g).val = _
  refine Eq.trans ?_ ((congrArg Units.val h).trans ?_)
  · rw [charUnit_eq_splitTorusMonomial,charUnit_eq_splitTorusMonomial,Over.comp_left,
      Over.comp_left _ (ρ).symm.hom.hom.hom,hg,Over.comp_left,← Category.assoc]
    rfl
  · rw [charUnit_eq_splitTorusMonomial,hx,hk]
    rfl

/-- At a chosen section the marked scalar is the monomial of the transported character. -/
theorem bigJFixed_loop_character {Q W D : StackInGroupoids.{0}}
    {p : St Q ⟶ St D} (ξ : p ≅ p)
    {Y : SchPseudofunctor.{0}} (b : St D ⟶ Y)
    {hG : IsGroupoidValued Y} {hS : Y.IsStack Scheme.fppfTopology}
    (N : StackFiniteLocallyFreeModule ⟨Y,hG,hS⟩)
    (s : St Q ⟶ St W) (t : St W ⟶ St (schemeStack (Torus).X.left))
    (f₀ : St Q ⟶ St (schemeStack (G).X.left))
    (σ : Torus ⟶ Torus) (a : I₁ →₀ ℤ) (κ : Fin 1 →₀ ℤ)
    (ha : σ ≫ ch a = ch up[κ])
    (hf : s.vcomp t = f₀.vcomp (schemeStackMap ((ρ).hom.hom.hom ≫ σ.hom.hom).left))
    (h : ∀ S (x : (St Q).obj ⟨op S⟩), ∃ (U : Over Ground) (e : U.left = S) (g : U ⟶ (Torus).X),
      eqToHom e.symm ≫ g.left = ((ap(t,S)).obj ((ap(s,S)).obj x)).down.as ∧
      BigJFixedLoopScalar p ξ b N S x
        ((eqToHom e.symm).appTop.hom (charUnit (ρ).symm a (𝟙 U ≫ g)).val)) :
    ∀ S (x : (St Q).obj ⟨op S⟩), BigJFixedLoopScalar p ξ b N S x
      ((Scheme.Γ.map ((ap(f₀,S)).obj x).down.as.op) (splitTorusMonomial Ground κ)) := by
  intro S x
  obtain ⟨U,e,g,hg,hs⟩ := h S x
  have ht := congrArg (fun f : St Q ⟶ St (schemeStack (Torus).X.left) => ((ap(f,S)).obj x).down.as) hf
  rw [← bigJFixed_loop_monomial σ a κ ha ((ap(f₀,S)).obj x).down.as U e g (hg.trans ht)]
  exact hs
end HodgeAtoms.Stack
