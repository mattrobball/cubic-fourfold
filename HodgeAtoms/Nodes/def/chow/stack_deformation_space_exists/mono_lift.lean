module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section Functors

open Stacks.CategoryTheory.Limits.CategoricalPullback

/-- The second projection of a categorical pullback along a fully faithful functor is an equivalence
if every object of the second factor comes from an object of the first. -/
private theorem isEquivalence_π₂ {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (F : A ⥤ C) (G : B ⥤ C) [F.Full] [F.Faithful] (h : ∀ b, ∃ a, Nonempty (F.obj a ≅ G.obj b)) :
    (CategoricalPullback.π₂ F G).IsEquivalence where
  faithful := ⟨fun {x y f g} e => by
    have e' : f.snd = g.snd := e
    refine CategoricalPullback.hom_ext (F.map_injective ?_) e'
    rw [← cancel_mono y.iso.hom, f.w, g.w, e']⟩
  full := ⟨fun {x y} f => ⟨⟨F.preimage (x.iso.hom ≫ G.map f ≫ y.iso.inv), f, by
    rw [F.map_preimage]
    exact (Category.assoc _ _ _).trans (congrArg (fun k => x.iso.hom ≫ k)
      ((Category.assoc _ _ _).trans ((congrArg (fun k => G.map f ≫ k) y.iso.inv_hom_id).trans
        (Category.comp_id _))))⟩, rfl⟩⟩
  essSurj := ⟨fun b => by
    obtain ⟨a, ⟨e⟩⟩ := h b
    exact ⟨⟨a, b, e⟩, ⟨Iso.refl b⟩⟩⟩

/-- A square of categories over discrete categories is 2-Cartesian if its left functor is fully
faithful, the functor of discrete categories is injective and the left functor hits every object
whose image comes from the discrete category. -/
private theorem isEquivalence_squareComparison_of_discrete {A B C D : Type*} [Category* A]
    [Category* B] [Category* C] [Category* D] (T : A ⥤ B) (L : A ⥤ C) (R : B ⥤ D) (M : C ⥤ D)
    (α : T ⋙ R ≅ L ⋙ M) [L.Full] [L.Faithful] (hB : ∀ b b' : B, Subsingleton (b ⟶ b'))
    (hD : ∀ d d' : D, Subsingleton (d ⟶ d'))
    (hR : ∀ b b', Nonempty (R.obj b ≅ R.obj b') → Nonempty (b ≅ b'))
    (h : ∀ b c, Nonempty (R.obj b ≅ M.obj c) → ∃ a, Nonempty (L.obj a ≅ c)) :
    (squareComparison T L R M α).IsEquivalence where
  faithful := ⟨fun {x y f g} e => L.map_injective
    (congrArg (fun k => CategoricalPullback.Hom.snd k) e)⟩
  full := ⟨fun {x y} f => ⟨L.preimage f.snd,
    CategoricalPullback.hom_ext (@Subsingleton.elim _ (hB _ _) _ _) (L.map_preimage f.snd)⟩⟩
  essSurj := ⟨fun b => by
    obtain ⟨a, ⟨e⟩⟩ := h b.fst b.snd ⟨b.iso⟩
    obtain ⟨k⟩ := hR (T.obj a) b.fst ⟨α.app a ≪≫ M.mapIso e ≪≫ b.iso.symm⟩
    exact ⟨a, ⟨CategoricalPullback.mkIso k e (@Subsingleton.elim _ (hD _ _) _ _)⟩⟩⟩

end Functors

/-- A morphism to `Z` all of whose objects lift to a closed substack `W` of `Z` factors through
`W`. -/
theorem exists_factor_closedImmersion {B : Scheme.{u}} {W Z G : StackOver B}
    (w : StackOver.Hom W Z) (hw : IsClosedImmersion w.left) (φ : StackOver.Hom G Z)
    (h : ∀ (S : Scheme.{u}) (x : G.X.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ y : W.X.toSchPseudofunctor.obj ⟨op S⟩,
        Nonempty ((w.left.app ⟨op S⟩).toFunctor.obj y ≅ (φ.left.app ⟨op S⟩).toFunctor.obj x)) :
    ∃ ψ : StackOver.Hom G W,
      Nonempty (@Iso (G.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (ψ.left.vcomp w.left) φ.left) := by
  let sn : StackInGroupoids.Hom (twoFibreProductStack w.left φ.left) G.X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w.left φ.left
  let P : StackOver B := ⟨twoFibreProductStack w.left φ.left, sn.vcomp G.toBase⟩
  let s : StackOver.Hom P G := Over.homMk sn rfl
  have hs : sn.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff sn).2 fun S => by
    obtain ⟨h₁, h₂⟩ := isClosedImmersion_fibrewise_fullyFaithful w.left hw S
    exact isEquivalence_π₂ (w.left.app ⟨op S⟩).toFunctor (φ.left.app ⟨op S⟩).toFunctor (h S)
  obtain ⟨s', -, ⟨e⟩, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv s hs
  let w' : W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := w.left
  let φ' : G.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := φ.left
  let σ : G.X.toSchPseudofunctor ⟶ (twoFibreProductStack w.left φ.left).toSchPseudofunctor := s'.left
  let p : (twoFibreProductStack w.left φ.left).toSchPseudofunctor ⟶ W.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} w.left φ.left
  let r : (twoFibreProductStack w.left φ.left).toSchPseudofunctor ⟶ G.X.toSchPseudofunctor := sn
  let γ : p ≫ w' ≅ r ≫ φ' := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} w.left φ.left
  let e' : σ ≫ r ≅ 𝟙 _ := e
  let ζ : (σ ≫ p) ≫ w' ≅ φ' := α_ σ p w' ≪≫ Bicategory.whiskerLeftIso σ γ ≪≫ (α_ σ r φ').symm ≪≫
    Bicategory.whiskerRightIso e' φ' ≪≫ λ_ φ'
  let ψ : StackInGroupoids.Hom G.X W.X := σ ≫ p
  have h1 : ψ.vcomp W.toBase = G.toBase := by
    have hW : w.left.vcomp Z.toBase = W.toBase := Over.w w
    have hG : φ.left.vcomp Z.toBase = G.toBase := Over.w φ
    let z : Z.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor := Z.toBase
    have h2 : (ψ.vcomp w.left).vcomp Z.toBase = φ.left.vcomp Z.toBase :=
      hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ζ z)
    rw [← hW, ← hG, ← h2]
    exact vcomp_assoc_schemeStack ψ w.left Z.toBase
  exact ⟨Over.homMk ψ h1, ⟨ζ⟩⟩

/-- Let `z : B' ⟶ A` be a monomorphism of schemes, `p : D ⟶ h_A` a morphism of stacks and `i : G ⟶ D`
a fully faithful morphism whose image consists of the objects `x` with `p(x)` factoring through `z`.
Then `G` is the base change of `z` along `p`. -/
theorem isTwoCartesian_of_mono_fibre {G D : StackInGroupoids.{u}} {B' A : Scheme.{u}} (z : B' ⟶ A)
    [Mono z] (p : StackInGroupoids.Hom D (schemeStack A)) (i : StackInGroupoids.Hom G D)
    (hi : ∀ S : Scheme.{u}, (i.app ⟨op S⟩).toFunctor.Faithful ∧ (i.app ⟨op S⟩).toFunctor.Full)
    (r : StackInGroupoids.Hom G (schemeStack B'))
    (hr : r.vcomp (schemeStackMap z) = i.vcomp p)
    (h : ∀ (S : Scheme.{u}) (x : D.toSchPseudofunctor.obj ⟨op S⟩) (g : S ⟶ B'),
      g ≫ z = ((p.app ⟨op S⟩).toFunctor.obj x).down.as →
        ∃ y : G.toSchPseudofunctor.obj ⟨op S⟩, Nonempty ((i.app ⟨op S⟩).toFunctor.obj y ≅ x)) :
    IsTwoCartesian r i (schemeStackMap z) p := by
  let r' : G.toSchPseudofunctor ⟶ (schemeStack B').toSchPseudofunctor := r
  let i' : G.toSchPseudofunctor ⟶ D.toSchPseudofunctor := i
  let z' : (schemeStack B').toSchPseudofunctor ⟶ (schemeStack A).toSchPseudofunctor :=
    schemeStackMap z
  let p' : D.toSchPseudofunctor ⟶ (schemeStack A).toSchPseudofunctor := p
  let c : r' ≫ z' ≅ i' ≫ p' := eqToIso hr
  refine ⟨{
    isGroupoidValued_source := fun T => (schemeStack B').isGroupoid T
    isGroupoidValued_target := fun T => (schemeStack A).isGroupoid T
    isGroupoidValued_base := fun T => D.isGroupoid T
    apex := G.toSchPseudofunctor
    fst := r'
    snd := i'
    comm := c
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  obtain ⟨h₁, h₂⟩ := hi b.unop
  have hsub : ∀ (Y : Scheme.{u}) (x y : (schemeStack Y).toSchPseudofunctor.obj ⟨b⟩),
      Subsingleton (x ⟶ y) := fun Y x y =>
    ⟨fun f g => Discrete.hom_eq (X := x.down) (Y := y.down)⟩
  refine isEquivalence_squareComparison_of_discrete (r'.app ⟨b⟩).toFunctor (i'.app ⟨b⟩).toFunctor
    (z'.app ⟨b⟩).toFunctor (p'.app ⟨b⟩).toFunctor
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨b⟩)) (hsub B') (hsub A) ?_ ?_
  · rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ⟨k⟩
    have hk : x ≫ z = y ≫ z := Pseudofunctor.ofPresheaf.eq_of_hom k.hom
    have hxy : x = y := (cancel_mono z).1 hk
    subst hxy
    exact ⟨Iso.refl _⟩
  · rintro ⟨⟨g⟩⟩ x ⟨k⟩
    exact h b.unop x g (Pseudofunctor.ofPresheaf.eq_of_hom k.hom)

end HodgeAtoms.Stack
