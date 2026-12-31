module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_present
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ring_sections
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "ev(" A "," i ")" => (Under.post (X := A) ((evaluation _ _).obj i)).mapArrow
local notation "res(" B "," j "," α ")" =>
  (Under.post (X := B) ((evaluation _ _).obj j) ⋙ Under.map α).mapArrow


open CategoryTheory.Sheaf
/-- For a morphism of ringed topoi the two sectionwise polynomial maps are
natural at all compatible pairs of points of the inverse image. -/
theorem bigJFixed_tower_points {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {A P R : Sheaf J CommRingCat.{w}} {B Q S : Sheaf K CommRingCat.{w}}
    (u : A ⟶ P) (v : P ⟶ R) (u' : B ⟶ Q) (v' : Q ⟶ S)
    (g : RingedToposMorphism R S)
    (a : (ringedInverseImage g.geometric).obj A ⟶ B)
    (b : (ringedInverseImage g.geometric).obj P ⟶ Q)
    (ha : (ringedInverseImage g.geometric).map u ≫ b = a ≫ u')
    (hb : (ringedInverseImage g.geometric).map v ≫ g.structureMap = b ≫ v') :
    let E := fun V => (presheafToSheaf J (Type w)).obj (yoneda.obj V)
    let I := Σ V : C, Σ U : D, (g.geometric.L.obj (E V)).obj.obj (op U)
    let i := fun t : I => op t.1
    let j := fun t : I => op t.2.1
    let α := fun t : I => CommRingCat.ofHom (cotangentPulledBackRingSections g.geometric a t.2.2)
    let β := fun t : I => CommRingCat.ofHom (cotangentPulledBackRingSections g.geometric b t.2.2)
    let γ := fun t : I => CommRingCat.ofHom (cotangentPulledBackRingSections g.geometric g.structureMap t.2.2)
    let X := towerTarget u.hom v.hom
    let Y := towerTarget u'.hom v'.hom
    let Z := presheafCotangentAugmentedStages u.hom
    let Z' := presheafCotangentAugmentedStages u'.hom
    let W := towerStages u.hom v.hom
    let T := W ⋙ Over.forget X
    let W' := towerStages u'.hom v'.hom
    let T' := W' ⋙ Over.forget Y
    ∃ (ℓ : ∀ n, (Z.obj n).left.right ⟶ (T.obj n).left.right)
      (ℓ' : ∀ n, (Z'.obj n).left.right ⟶ (T'.obj n).left.right),
    (∀ {n m} (θ : n ⟶ m), (Z.map θ).left.right ≫ ℓ m = ℓ n ≫ (T.map θ).left.right) ∧
    (∀ n, (Z.obj n).left.hom ≫ ℓ n = (T.obj n).left.hom) ∧
    (∀ n, ℓ n ≫ (W.obj n).hom.left.right =
      (Z.obj n).hom.right) ∧
    (∀ {n m} (θ : n ⟶ m), (Z'.map θ).left.right ≫ ℓ' m = ℓ' n ≫ (T'.map θ).left.right) ∧
    (∀ n, (Z'.obj n).left.hom ≫ ℓ' n = (T'.obj n).left.hom) ∧
    (∀ n, ℓ' n ≫ (W'.obj n).hom.left.right =
      (Z'.obj n).hom.right) ∧
    let Zr := presheafCotangentAugmentedStages v.hom
    ∃ (ψ : ∀ n, (T.obj n).right.right ⟶ (Zr.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (T.map θ).right.right ≫ ψ m = ψ n ≫ (Zr.map θ).left.right) ∧
      (∀ n, ψ n ≫ (Zr.obj n).hom.right = (W.obj n).hom.right.right) ∧
      (∀ n, (T.obj n).hom.right ≫ ψ n = (W.obj n).hom.left.right ≫ (Zr.obj n).left.hom) ∧
    let Zr' := presheafCotangentAugmentedStages v'.hom
    ∃ (ψ' : ∀ n, (T'.obj n).right.right ⟶ (Zr'.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (T'.map θ).right.right ≫ ψ' m = ψ' n ≫ (Zr'.map θ).left.right) ∧
      (∀ n, ψ' n ≫ (Zr'.obj n).hom.right = (W'.obj n).hom.right.right) ∧
      (∀ n, (T'.obj n).hom.right ≫ ψ' n = (W'.obj n).hom.left.right ≫ (Zr'.obj n).left.hom) ∧
    ∃ r : ∀ t, T ⋙ ev(A.obj,i t) ⟶ T' ⋙ res(B.obj,j t,α t),
      (∀ t n,
        ((W.obj n).hom.left.right.app (i t) ≫ β t =
          ((r t).app n).left.right ≫
            (W'.obj n).hom.left.right.app (j t)) ∧
        ((W.obj n).hom.right.right.app (i t) ≫ γ t =
          ((r t).app n).right.right ≫
            (W'.obj n).hom.right.right.app (j t))) ∧
      (∀ t n (x : (Z.obj (op (SimplexCategory.mk n))).left.right.obj (i t)),
        ((r t).app (op (SimplexCategory.mk n))).left.right
          ((ℓ (op (SimplexCategory.mk n))).app (i t) x) =
          (ℓ' (op (SimplexCategory.mk n))).app (j t) ((stageEquiv u'.hom (j t) (n+1)).symm
            (TauCeti.PolynomialResolution.map (α t).hom (β t).hom (n+1)
              (stageEquiv u.hom (i t) (n+1) x)))) ∧
      (∀ t n (x : (T.obj (op (SimplexCategory.mk n))).right.right.obj (i t)),
        (ψ' (op (SimplexCategory.mk n))).app (j t)
          (((r t).app (op (SimplexCategory.mk n))).right.right x) =
          (stageEquiv v'.hom (j t) (n+1)).symm
            (TauCeti.PolynomialResolution.map (β t).hom (γ t).hom (n+1)
              (stageEquiv v.hom (i t) (n+1) ((ψ (op (SimplexCategory.mk n))).app (i t) x)))) ∧
      ∀ (t s : I) (c : s.1 ⟶ t.1) (d : s.2.1 ⟶ t.2.1),
        (g.geometric.L.obj (E t.1)).obj.map d.op t.2.2 =
          (g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map c))).hom.app (j s) s.2.2 →
        ∀ n, (T.obj n).left.right.map c.op ≫ ((r s).app n).left.right =
          ((r t).app n).left.right ≫ (T'.obj n).left.right.map d.op ∧
          (T.obj n).right.right.map c.op ≫ ((r s).app n).right.right =
          ((r t).app n).right.right ≫ (T'.obj n).right.right.map d.op := by
  intro E I i j α β γ
  have h (t : I) : u.hom.app (i t) ≫ β t = α t ≫ u'.hom.app (j t) :=
    CommRingCat.hom_ext (cotangentPulledBackRingSections_square g.geometric u u' a b ha t.2.2).symm
  have k (t : I) : v.hom.app (i t) ≫ γ t = β t ≫ v'.hom.app (j t) :=
    CommRingCat.hom_ext (cotangentPulledBackRingSections_square g.geometric v v' b g.structureMap hb t.2.2).symm
  obtain ⟨l,l',h₁,h₂,h₃,h₄,h₅,h₆,ψ,n₁,e₁,c₁,ψ',n₂,e₂,c₂,r,hr,gen,sub,sq⟩ :=
    bigJFixed_tower_present u.hom v.hom u'.hom v'.hom i j α β γ h k
  intro X Y Z Z' W T W' T'
  refine ⟨l,l',h₁,h₂,h₃,h₄,h₅,h₆,ψ,n₁,e₁,c₁,ψ',n₂,e₂,c₂,r,hr,gen,sub,?_⟩
  intro t s c d hp
  exact sq t s c.op d.op
    (bigJFixed_ring_sections g.geometric a c d _ _ hp)
    (bigJFixed_ring_sections g.geometric b c d _ _ hp)
    (bigJFixed_ring_sections g.geometric g.structureMap c d _ _ hp)

end HodgeAtoms.Stack
