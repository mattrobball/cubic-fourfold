module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.direct_image_ring_sheaves
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism_public.f_u

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe w

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The direct-image ring map constructed from the given pointwise ring maps, together
with its evaluation on sections of the original structure presheaf. -/
@[no_expose]
def f_u_ringed_direct_image_map_data
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ Sheaf K (Type w))
    [HasBinaryProducts C] [HasPullbacks C]
    [PreservesLimitsOfShape (Discrete WalkingPair) u]
    [PreservesLimitsOfShape WalkingCospan u]
    (h_sieve : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))]
    (O₀ : Cᵒᵖ ⥤ CommRingCat.{w}) (R : Sheaf K CommRingCat.{w})
    (φ : ∀ (c : C), O₀.obj (op c) →
      (u.obj c ⟶ (sheafCompose K (forget CommRingCat.{w})).obj R))
    (h_zero : ∀ (c : C) (U : D) (p : (u.obj c).obj.obj (op U)),
      (show R.obj.obj (op U) from (φ c 0).hom.app (op U) p) = (0 : R.obj.obj (op U)))
    (h_one : ∀ (c : C) (U : D) (p : (u.obj c).obj.obj (op U)),
      (show R.obj.obj (op U) from (φ c 1).hom.app (op U) p) = (1 : R.obj.obj (op U)))
    (h_add : ∀ (c : C) (a b : O₀.obj (op c)) (U : D) (p : (u.obj c).obj.obj (op U)),
      (show R.obj.obj (op U) from (φ c (a + b)).hom.app (op U) p) =
        (show R.obj.obj (op U) from (φ c a).hom.app (op U) p) +
          (show R.obj.obj (op U) from (φ c b).hom.app (op U) p))
    (h_mul : ∀ (c : C) (a b : O₀.obj (op c)) (U : D) (p : (u.obj c).obj.obj (op U)),
      (show R.obj.obj (op U) from (φ c (a * b)).hom.app (op U) p) =
        (show R.obj.obj (op U) from (φ c a).hom.app (op U) p) *
          (show R.obj.obj (op U) from (φ c b).hom.app (op U) p))
    (h_nat : ∀ {c c' : C} (k : c ⟶ c') (s : O₀.obj (op c')),
      u.map k ≫ φ c' s = φ c (O₀.map k.op s)) :
    let geom := f_u J K u h_sieve
    { β : (presheafToSheaf J CommRingCat.{w}).obj O₀ ⟶
        (Sheaf.ringedDirectImage geom).obj R //
      ∀ (c : C) (s : O₀.obj (op c)),
        ((sheafCompose J (forget CommRingCat.{w})).map β).hom.app (op c)
          ((toSheafify J O₀).app (op c) s) =
          (show ((Sheaf.ringedDirectImage geom).obj R).obj.obj (op c) from φ c s) } := by
  intro geom
  let G := sheafCompose K (forget CommRingCat.{w})
  let T := (Sheaf.ringedDirectImage geom).obj R
  -- Compute the ring operations in T.obj.obj (op c) pointwise on (u.obj c ⟶ G.obj R).
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesLimitsOfSize.{0, 0} geom.R := geom.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts geom.R := inferInstance
  let : geom.R.Braided := Functor.Braided.ofChosenFiniteProducts geom.R
  have hT_zero : ∀ (c : C) (U : D) (p : (u.obj c).obj.obj (op U)),
      (show R.obj.obj (op U) from ((0 : T.obj.obj (op c)) : u.obj c ⟶ G.obj R).hom.app (op U) p) =
        (0 : R.obj.obj (op U)) := by
    intro c U p
    rfl
  have hT_one : ∀ (c : C) (U : D) (p : (u.obj c).obj.obj (op U)),
      (show R.obj.obj (op U) from ((1 : T.obj.obj (op c)) : u.obj c ⟶ G.obj R).hom.app (op U) p) =
        (1 : R.obj.obj (op U)) := by
    intro c U p
    rfl
  have hμ_app : ∀ (c : C) (x y : u.obj c ⟶ G.obj R),
      let xy : (geom.R.obj (G.obj R) ⊗ geom.R.obj (G.obj R)).obj.obj (op c) := (x, y)
      let m : u.obj c ⟶ G.obj R ⊗ G.obj R :=
        (Functor.LaxMonoidal.μ geom.R (G.obj R) (G.obj R)).hom.app (op c) xy
      m ≫ CartesianMonoidalCategory.fst (G.obj R) (G.obj R) = x ∧
        m ≫ CartesianMonoidalCategory.snd (G.obj R) (G.obj R) = y := by
    intro c x y
    let xy : (geom.R.obj (G.obj R) ⊗ geom.R.obj (G.obj R)).obj.obj (op c) := (x, y)
    have h1 := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom
          (Functor.Monoidal.μ_fst geom.R (G.obj R) (G.obj R))) (op c)) xy
    have h2 := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app
        (congrArg InducedCategory.Hom.hom
          (Functor.Monoidal.μ_snd geom.R (G.obj R) (G.obj R))) (op c)) xy
    exact ⟨h1, h2⟩
  have hT_add : ∀ (c : C) (x y : T.obj.obj (op c)) (U : D) (p : (u.obj c).obj.obj (op U)),
      (show R.obj.obj (op U) from
        (((x + y : T.obj.obj (op c)) : u.obj c ⟶ G.obj R).hom.app (op U) p)) =
        (show R.obj.obj (op U) from ((x : u.obj c ⟶ G.obj R).hom.app (op U) p)) +
          (show R.obj.obj (op U) from ((y : u.obj c ⟶ G.obj R).hom.app (op U) p)) := by
    intro c x y U p
    obtain ⟨h1, h2⟩ := hμ_app c x y
    have h1p := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h1) (op U)) p
    have h2p := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h2) (op U)) p
    let xy : (geom.R.obj (G.obj R) ⊗ geom.R.obj (G.obj R)).obj.obj (op c) := (x, y)
    change (show R.obj.obj (op U) from
        (((Functor.LaxMonoidal.μ geom.R (G.obj R) (G.obj R)).hom.app (op c) xy).hom.app
          (op U) p).1) +
      (show R.obj.obj (op U) from
        (((Functor.LaxMonoidal.μ geom.R (G.obj R) (G.obj R)).hom.app (op c) xy).hom.app
          (op U) p).2) = _
    exact congrArg₂ (· + ·) h1p h2p
  have hT_mul : ∀ (c : C) (x y : T.obj.obj (op c)) (U : D) (p : (u.obj c).obj.obj (op U)),
      (show R.obj.obj (op U) from
        (((x * y : T.obj.obj (op c)) : u.obj c ⟶ G.obj R).hom.app (op U) p)) =
        (show R.obj.obj (op U) from ((x : u.obj c ⟶ G.obj R).hom.app (op U) p)) *
          (show R.obj.obj (op U) from ((y : u.obj c ⟶ G.obj R).hom.app (op U) p)) := by
    intro c x y U p
    obtain ⟨h1, h2⟩ := hμ_app c x y
    have h1p := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h1) (op U)) p
    have h2p := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h2) (op U)) p
    let xy : (geom.R.obj (G.obj R) ⊗ geom.R.obj (G.obj R)).obj.obj (op c) := (x, y)
    change (show R.obj.obj (op U) from
        (((Functor.LaxMonoidal.μ geom.R (G.obj R) (G.obj R)).hom.app (op c) xy).hom.app
          (op U) p).1) *
      (show R.obj.obj (op U) from
        (((Functor.LaxMonoidal.μ geom.R (G.obj R) (G.obj R)).hom.app (op c) xy).hom.app
          (op U) p).2) = _
    exact congrArg₂ (· * ·) h1p h2p
  let η : O₀ ⟶ T.obj :=
    { app := fun c =>
        letI : CommRing (T.obj.obj c) := (T.obj.obj c).commRing
        @CommRingCat.ofHom (O₀.obj c) (T.obj.obj c)
          (O₀.obj c).commRing (T.obj.obj c).commRing
          { toFun := fun s => φ c.unop s
            map_zero' := by
              change (φ c.unop 0 : u.obj c.unop ⟶ G.obj R) = (0 : T.obj.obj c)
              apply ObjectProperty.hom_ext
              ext U p
              exact (h_zero c.unop U.unop p).trans (hT_zero c.unop U.unop p).symm
            map_one' := by
              change (φ c.unop 1 : u.obj c.unop ⟶ G.obj R) = (1 : T.obj.obj c)
              apply ObjectProperty.hom_ext
              ext U p
              exact (h_one c.unop U.unop p).trans (hT_one c.unop U.unop p).symm
            map_add' := fun a b => by
              change (φ c.unop (a + b) : u.obj c.unop ⟶ G.obj R) =
                ((show T.obj.obj c from φ c.unop a) + (show T.obj.obj c from φ c.unop b) : T.obj.obj c)
              apply ObjectProperty.hom_ext
              ext U p
              exact (h_add c.unop a b U.unop p).trans
                (hT_add c.unop (φ c.unop a) (φ c.unop b) U.unop p).symm
            map_mul' := fun a b => by
              change (φ c.unop (a * b) : u.obj c.unop ⟶ G.obj R) =
                ((show T.obj.obj c from φ c.unop a) * (show T.obj.obj c from φ c.unop b) : T.obj.obj c)
              apply ObjectProperty.hom_ext
              ext U p
              exact (h_mul c.unop a b U.unop p).trans
                (hT_mul c.unop (φ c.unop a) (φ c.unop b) U.unop p).symm }
      naturality := fun c c' k => by
        ext s
        exact (h_nat k.unop s).symm }
  let β : (presheafToSheaf J CommRingCat.{w}).obj O₀ ⟶ T :=
    ((sheafificationAdjunction J CommRingCat.{w}).homEquiv O₀ T).symm η
  refine ⟨β, fun c s => ?_⟩
  have hβ : (toSheafify J O₀ ≫ β.hom) = η := by
    have h := ((sheafificationAdjunction J CommRingCat.{w}).homEquiv O₀ T).apply_symm_apply η
    exact h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hβ (op c)) s

/-- Constructing a ring-sheaf morphism `a_J(O₀) ⟶ (f_u)_* R` from a natural family of pointwise
ring-homomorphic sheaf maps `O₀(c) → (u(c) ⟶ |R|)`. -/
@[blueprint "f_u_ringed_direct_image_map"]
theorem f_u_ringed_direct_image_map
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ Sheaf K (Type w))
    [HasBinaryProducts C] [HasPullbacks C]
    [PreservesLimitsOfShape (Discrete WalkingPair) u]
    [PreservesLimitsOfShape WalkingCospan u]
    (h_sieve : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))]
    (O₀ : Cᵒᵖ ⥤ CommRingCat.{w}) (R : Sheaf K CommRingCat.{w})
    (φ : ∀ (c : C), O₀.obj (op c) →
      (u.obj c ⟶ (sheafCompose K (forget CommRingCat.{w})).obj R))
    (h_zero : ∀ (c : C) (U : D) (p : (u.obj c).obj.obj (op U)),
      (show R.obj.obj (op U) from (φ c 0).hom.app (op U) p) = (0 : R.obj.obj (op U)))
    (h_one : ∀ (c : C) (U : D) (p : (u.obj c).obj.obj (op U)),
      (show R.obj.obj (op U) from (φ c 1).hom.app (op U) p) = (1 : R.obj.obj (op U)))
    (h_add : ∀ (c : C) (a b : O₀.obj (op c)) (U : D) (p : (u.obj c).obj.obj (op U)),
      (show R.obj.obj (op U) from (φ c (a + b)).hom.app (op U) p) =
        (show R.obj.obj (op U) from (φ c a).hom.app (op U) p) +
          (show R.obj.obj (op U) from (φ c b).hom.app (op U) p))
    (h_mul : ∀ (c : C) (a b : O₀.obj (op c)) (U : D) (p : (u.obj c).obj.obj (op U)),
      (show R.obj.obj (op U) from (φ c (a * b)).hom.app (op U) p) =
        (show R.obj.obj (op U) from (φ c a).hom.app (op U) p) *
          (show R.obj.obj (op U) from (φ c b).hom.app (op U) p))
    (h_nat : ∀ {c c' : C} (k : c ⟶ c') (s : O₀.obj (op c')),
      u.map k ≫ φ c' s = φ c (O₀.map k.op s)) :
    let geom := f_u J K u h_sieve
    ∃ β : (presheafToSheaf J CommRingCat.{w}).obj O₀ ⟶
        (Sheaf.ringedDirectImage geom).obj R,
      ∀ (c : C) (s : O₀.obj (op c)),
        ((sheafCompose J (forget CommRingCat.{w})).map β).hom.app (op c)
          ((toSheafify J O₀).app (op c) s) =
          (show ((Sheaf.ringedDirectImage geom).obj R).obj.obj (op c) from φ c s) := by
  let β := f_u_ringed_direct_image_map_data J K u h_sieve O₀ R φ
    h_zero h_one h_add h_mul h_nat
  exact ⟨β.val, β.property⟩

end HodgeAtoms.Stack
