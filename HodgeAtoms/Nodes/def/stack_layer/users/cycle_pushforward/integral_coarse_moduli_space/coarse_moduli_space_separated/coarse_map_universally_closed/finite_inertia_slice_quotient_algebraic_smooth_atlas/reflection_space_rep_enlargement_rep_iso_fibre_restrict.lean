module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.exists_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_vertical_iso_of_terminal
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.BasePullback
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
public import StacksFrontier.AlgebraicGeometry.Spaces.ChangeOfBigSiteAlgebraSheaf
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverIso
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.SliceBaseChangeComposite

/-!
# Restriction of the 2-fibre product to the smaller big fppf site

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_enlargement_rep_iso`:
the first projection of the 2-fibre product over `B` is equivalent over the `B`-site over `T`
to the base pullback along the site inclusion `K` of the first projection of the 2-fibre product
over `B'`. The two points over `T` agree on objects with the point of `tcal` (by `hylink` and
`hylink'`), hence are vertically isomorphic after the total-category inclusions from `B` to `B'`
(by cartesian factorization from the terminal object `id_T` of the slice over `T`); transporting
the fibre-product data along the total inclusions and along that vertical isomorphism gives the
equivalence of fibre products.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Restriction of the 2-fibre product to the smaller site: the first projection of the
2-fibre product over `B` is equivalent over the `B`-site over `T` to the base pullback along
`K` of the first projection of the 2-fibre product over `B'`, the points `y` and `y'` both
agreeing on objects with the point of `tcal`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_enlargement_rep_iso_fibre_restrict"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_enlargement_rep_iso_fibreRestrict
    (Ua : Scheme.{u}) (𝒳 : StackOver (⊤_ Scheme.{u}))
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u}))
    (T : Scheme.{u}) (hT : B.Contains T)
    (t𝒳 : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ht𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ T),
      𝒳.str ((t𝒳.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from T)
    (y : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
    (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
    (hylink : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).obj
        (y.obj W) =
      (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
    (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
    (hT' : B'.Contains T)
    (y' : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
    (hy' : y' ⋙ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
    (hylink' : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
        (y'.obj W) =
      (StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
    (K : Stacks.AlgebraicGeometry.BigFppfOver B T hT ⥤ Stacks.AlgebraicGeometry.BigFppfOver B' T hT')
    (hKfull : K.Full) (hKfaithful : K.Faithful)
    (hKobj : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B T hT, K.obj W =
      Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained
        hBB' W.left.property) W.hom.hom)
    (hKmap : ∀ {W W' : Stacks.AlgebraicGeometry.BigFppfOver B T hT} (f : W ⟶ W'), HEq (K.map f).left.hom f.left.hom) :
    Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p
          y
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
      (Stacks.CategoryTheory.BasedCategory.basePullback K
        (CategoryTheory.BasedCategory.ofFunctor
          (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
                (Limits.terminal.from T)).hom)
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
                (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
              (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
              y'
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver))))).p) := by
  classical
  -- Transfer of `IsHomLift` across a functor square over possibly different bases.
  have transfer : ∀ {C C' A A' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
      [Category.{u} A] [Category.{u} A'] {p : A ⥤ C} {p' : A' ⥤ C'} {F : A ⥤ A'} {G : C ⥤ C'}
      (hFG : F ⋙ p' = p ⋙ G) {R S : C} {a b : A} (f : R ⟶ S) (φ : a ⟶ b),
      p.IsHomLift f φ → p'.IsHomLift (G.map f) (F.map φ) := by
    intro C C' A A' _ _ _ _ p p' F G hFG R S a b f φ hφ
    have hs : ∀ {X Y Z : C'} (e1 : X = Y) (e2 : Y = Z),
        eqToHom (e1.trans e2).symm = eqToHom e2.symm ≫ eqToHom e1.symm := by
      intro X Y Z e1 e2
      cases e1
      cases e2
      simp
    refine IsHomLift.of_fac' p' (G.map f) (F.map φ)
      ((Functor.congr_obj hFG a).trans (congrArg G.obj (IsHomLift.domain_eq p f φ)))
      ((Functor.congr_obj hFG b).trans (congrArg G.obj (IsHomLift.codomain_eq p f φ))) ?_
    rw [← Functor.comp_map, Functor.congr_hom hFG φ]
    simp only [Functor.comp_map, IsHomLift.fac' p f φ, Functor.map_comp, Functor.map_id,
      eqToHom_map, eqToHom_trans, eqToHom_trans_assoc, hs, Category.assoc]
  -- The inclusions of the two big sites and of their slices.
  set inclSch : B.Schemes ⥤ B'.Schemes :=
    Stacks.AlgebraicGeometry.inclusion (Classical.choose hBB') with hinclSch
  set inclTop : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hSB ⥤ Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' :=
    Stacks.AlgebraicGeometry.inclusionOver hBB' _ hSB with hinclTop
  set inclT : Over (B.obj hT) ⥤ Over (B'.obj hT') :=
    Stacks.AlgebraicGeometry.inclusionOver hBB' T hT with hinclT
  have hTop_post : inclTop = Over.post inclSch := rfl
  have hT_post : inclT = Over.post inclSch := rfl
  have hInclK : ∀ x : Over (B.obj hT), inclT.obj x = K.obj x := by
    intro x
    rw [hKobj x]
    rfl
  have hTF : inclT ⋙ Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
        (Limits.terminal.from T)).hom
      = Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom ⋙ inclTop := by
    rw [hT_post, hTop_post]
    rfl
  have hSchFF : inclSch.FullyFaithful := by
    refine { preimage := ?_, map_preimage := ?_, preimage_map := ?_ }
    · intro X Y g
      exact ObjectProperty.homMk g.hom
    · intro X Y g
      rfl
    · intro X Y f
      rfl
  have hTopFF : inclTop.FullyFaithful := by
    rw [hTop_post]
    exact Functor.FullyFaithful.over _ _ hSchFF
  have hTFF : inclT.FullyFaithful := by
    rw [hT_post]
    exact Functor.FullyFaithful.over _ _ hSchFF
  have hTopFull : inclTop.Full := hTopFF.full
  have hTopFaithful : inclTop.Faithful := hTopFF.faithful
  have hTFull : inclT.Full := hTFF.full
  have hTFaithful : inclT.Faithful := hTFF.faithful
  -- The inclusion of total categories induced by the inclusion of sites, for any stack
  let 𝒰 : StackOver (⊤_ Scheme.{u}) :=
    schemeOverStack (Over.mk (Limits.terminal.from Ua))
  set p𝒰B := (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒰).val.p with hp𝒰B
  set p𝒳B := (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p with hp𝒳B
  set p𝒰B' := (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒰).val.p with hp𝒰B'
  set p𝒳B' := (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p with hp𝒳B'
  set pBmap := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
    (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver) with hpBmap
  set pB'map := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
    (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver) with hpB'map
  obtain ⟨inclTot𝒰, incl𝒰, h𝒰obj0, h𝒰base0, h𝒰fiber0, hTot𝒰over,
      hinclTot𝒰comp, hinclTot𝒰full, hinclTot𝒰faithful, hincl𝒰full, hincl𝒰faithful⟩ :=
    StacksBridge.exists_totalInclusion_of_isContained B B' hSB hSB' hBB' 𝒰
  obtain ⟨inclTot𝒳, incl𝒳, h𝒳obj0, h𝒳base0, h𝒳fiber0, hTot𝒳over,
      hinclTot𝒳comp, hinclTot𝒳full, hinclTot𝒳faithful, hincl𝒳full, hincl𝒳faithful⟩ :=
    StacksBridge.exists_totalInclusion_of_isContained B B' hSB hSB' hBB' 𝒳
  have hincl𝒰obj : ∀ a, incl𝒰.obj a = ⟨⟨inclTop.obj a.base, a.fiber⟩, a.str_eq⟩ := h𝒰obj0
  have hincl𝒰base : ∀ {a b} (f : a ⟶ b), (incl𝒰.map f).base ≍ inclTop.map f.base := h𝒰base0
  have hincl𝒰fiber : ∀ {a b} (f : a ⟶ b), (incl𝒰.map f).fiber ≍ f.fiber := h𝒰fiber0
  have hincl𝒳obj : ∀ a, incl𝒳.obj a = ⟨⟨inclTop.obj a.base, a.fiber⟩, a.str_eq⟩ := h𝒳obj0
  have hincl𝒳base : ∀ {a b} (f : a ⟶ b), (incl𝒳.map f).base ≍ inclTop.map f.base := h𝒳base0
  have hincl𝒳fiber : ∀ {a b} (f : a ⟶ b), (incl𝒳.map f).fiber ≍ f.fiber := h𝒳fiber0
  have inclTot𝒰_base : inclTot𝒰 ⋙ p𝒰B' = p𝒰B ⋙ inclTop := hTot𝒰over
  have inclTot𝒳_base : inclTot𝒳 ⋙ p𝒳B' = p𝒳B ⋙ inclTop := hTot𝒳over
  have hbase𝒰 : ∀ a, (incl𝒰.obj a).base = inclTop.obj a.base :=
    fun a => congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒰 => z.base)
      (hincl𝒰obj a)
  have hbase𝒳 : ∀ a, (incl𝒳.obj a).base = inclTop.obj a.base :=
    fun a => congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 => z.base)
      (hincl𝒳obj a)
  have hfiber𝒰 : ∀ a, (incl𝒰.obj a).fiber ≍ a.fiber := by
    intro a
    rw [hincl𝒰obj a]
  have hfiber𝒳 : ∀ a, (incl𝒳.obj a).fiber ≍ a.fiber := by
    intro a
    rw [hincl𝒳obj a]
  -- Transport of an equality of morphisms across object equalities, from a heterogeneous one.
  have transport_eq : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y X' Y' : C} (e : X = X')
      (e' : Y = Y') (φ : X ⟶ Y) (ψ : X' ⟶ Y'), HEq φ ψ →
      φ = eqToHom e ≫ ψ ≫ eqToHom e'.symm := by
    intro C _ X Y X' Y' e e' φ ψ h
    cases e
    cases e'
    rw [eq_of_heq h]
    simp
  have eqToHom_heq3 : ∀ {C : Type (u + 1)} [Category.{u} C] {X₁ X₂ Y₁ Y₂ : C} (eX : X₁ = X₂)
      (eY : Y₁ = Y₂) (e₁ : X₁ = Y₁) (e₂ : X₂ = Y₂), HEq (eqToHom e₁) (eqToHom e₂) := by
    intro C _ X₁ X₂ Y₁ Y₂ eX eY e₁ e₂
    cases eX
    cases eY
    cases e₁
    cases e₂
    exact HEq.rfl
  have hpBmap_comp : pBmap ⋙ p𝒳B = p𝒰B :=
    Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor_comp_p _
  have hpB'map_comp : pB'map ⋙ p𝒳B' = p𝒰B' :=
    Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor_comp_p _
  -- Heterogeneous-equality helpers for the fibre computations below.
  have heq_fibre_comp : ∀ {S₁ S₂ : Scheme.{u}} (eS : S₁ = S₂)
      {X Y Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op S₁))}
      {X' Y' Z' : 𝒳.X.toSchPseudofunctor.obj (.mk (op S₂))}
      (eX : HEq X X') (eY : HEq Y Y') (eZ : HEq Z Z')
      (f : X ⟶ Y) (f' : X' ⟶ Y') (hf : HEq f f')
      (g : Y ⟶ Z) (g' : Y' ⟶ Z') (hg : HEq g g'), HEq (f ≫ g) (f' ≫ g') := by
    intro S₁ S₂ eS X Y Z X' Y' Z' eX eY eZ f f' hf g g' hg
    cases eS
    exact heq_comp (eq_of_heq eX) (eq_of_heq eY) (eq_of_heq eZ) hf hg
  have eqToHom_heq : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C} (e : X = Y),
      HEq (eqToHom e) (𝟙 Y) := by
    intro C _ X Y e
    cases e
    exact HEq.rfl
  have heq_transport : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y X' Y' : C} (e : X = X')
      (e' : Y = Y') (φ : X ⟶ Y), HEq φ (eqToHom e.symm ≫ φ ≫ eqToHom e') := by
    intro C _ X Y X' Y' e e' φ
    cases e
    cases e'
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      (HEq.rfl : HEq φ φ)
  have fiber_eqToHom_comp_heq : ∀ {𝒴 : StackOver (⊤_ Scheme.{u})} {B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
      {hS : B₀.Contains (⊤_ Scheme.{u})}
      {x y z : StacksBridge.ToBigFppfObj B₀ (⊤_ Scheme.{u}) hS 𝒴} (h : x = y) (φ : y ⟶ z),
      HEq (Pseudofunctor.CoGrothendieck.Hom.fiber (eqToHom h ≫ φ))
        (Pseudofunctor.CoGrothendieck.Hom.fiber φ) := by
    intro 𝒴 B₀ hS x y z h φ
    cases h
    rw [eqToHom_refl, Category.id_comp]
  have fiber_comp_eqToHom_heq : ∀ {𝒴 : StackOver (⊤_ Scheme.{u})} {B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
      {hS : B₀.Contains (⊤_ Scheme.{u})}
      {x y z : StacksBridge.ToBigFppfObj B₀ (⊤_ Scheme.{u}) hS 𝒴} (φ : x ⟶ y) (h : y = z),
      HEq (Pseudofunctor.CoGrothendieck.Hom.fiber (φ ≫ eqToHom h))
        (Pseudofunctor.CoGrothendieck.Hom.fiber φ) := by
    intro 𝒴 B₀ hS x y z φ h
    cases h
    rw [eqToHom_refl, Category.comp_id]
  have heq_app_obj : ∀ {S₁ S₂ : Scheme.{u}} (e : S₁ = S₂)
      {z : 𝒰.X.toSchPseudofunctor.obj (.mk (op S₁))}
      {w : 𝒰.X.toSchPseudofunctor.obj (.mk (op S₂))}, HEq z w →
      HEq ((pOver.left.app (.mk (op S₁))).toFunctor.obj z)
        ((pOver.left.app (.mk (op S₂))).toFunctor.obj w) := by
    intro S₁ S₂ e z w hz
    cases e
    cases hz
    exact HEq.rfl
  have heq_app_map : ∀ {S₁ S₂ : Scheme.{u}} (e : S₁ = S₂)
      {z₁ z₂ : 𝒰.X.toSchPseudofunctor.obj (.mk (op S₁))}
      {w₁ w₂ : 𝒰.X.toSchPseudofunctor.obj (.mk (op S₂))}
      (hz1 : HEq z₁ w₁) (hz2 : HEq z₂ w₂)
      {φ : z₁ ⟶ z₂} {ψ : w₁ ⟶ w₂}, HEq φ ψ →
      HEq ((pOver.left.app (.mk (op S₁))).toFunctor.map φ)
        ((pOver.left.app (.mk (op S₂))).toFunctor.map ψ) := by
    intro S₁ S₂ e z₁ z₂ w₁ w₂ hz1 hz2 φ ψ hφ
    cases e
    cases hz1
    cases hz2
    cases hφ
    exact HEq.rfl
  have heq_nat_app : ∀ {S₁ S₂ T₁ T₂ : Scheme.{u}} (eS : S₁ = S₂) (eT : T₁ = T₂)
      (k₁ : T₁ ⟶ S₁) (k₂ : T₂ ⟶ S₂), HEq k₁ k₂ →
      ∀ {z : 𝒰.X.toSchPseudofunctor.obj (.mk (op S₁))}
        {w : 𝒰.X.toSchPseudofunctor.obj (.mk (op S₂))}, HEq z w →
      HEq ((Cat.Hom.toNatIso (pOver.left.naturality k₁.op.toLoc)).hom.app z)
        ((Cat.Hom.toNatIso (pOver.left.naturality k₂.op.toLoc)).hom.app w) := by
    intro S₁ S₂ T₁ T₂ eS eT k₁ k₂ hk z w hz
    cases eS
    cases eT
    cases hk
    cases hz
    exact HEq.rfl
  have heq_pullback_obj : ∀ (𝒴 : StackOver (⊤_ Scheme.{u})) {S₁ S₂ T₁ T₂ : Scheme.{u}}
      (eS : S₁ = S₂) (eT : T₁ = T₂)
      (k₁ : T₁ ⟶ S₁) (k₂ : T₂ ⟶ S₂), HEq k₁ k₂ →
      ∀ {z : 𝒴.X.toSchPseudofunctor.obj (.mk (op S₁))}
        {w : 𝒴.X.toSchPseudofunctor.obj (.mk (op S₂))}, HEq z w →
      HEq (((𝒴.X.toSchPseudofunctor.map k₁.op.toLoc).toFunctor).obj z)
        (((𝒴.X.toSchPseudofunctor.map k₂.op.toLoc).toFunctor).obj w) := by
    intro 𝒴 S₁ S₂ T₁ T₂ eS eT k₁ k₂ hk z w hz
    cases eS
    cases eT
    cases hk
    cases hz
    exact HEq.rfl
  have heq_left_hom : ∀ {X X' Y Y' : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB'} (eX : X = X')
      (eY : Y = Y') {φ : X ⟶ Y} {ψ : X' ⟶ Y'}, HEq φ ψ → HEq φ.left.hom ψ.left.hom := by
    intro X X' Y Y' eX eY φ ψ h
    cases eX
    cases eY
    cases h
    exact HEq.rfl
  have heq_map : ∀ {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] (F : C ⥤ C')
      {X X' Y Y' : C} (eX : X = X') (eY : Y = Y') {φ : X ⟶ Y} {ψ : X' ⟶ Y'}, HEq φ ψ →
      HEq (F.map φ) (F.map ψ) := by
    intro C C' _ _ F X X' Y Y' eX eY φ ψ h
    cases eX
    cases eY
    cases h
    exact HEq.rfl
  have toObj_ext : ∀ {𝒴 : StackOver (⊤_ Scheme.{u})} {B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
      {hS : B₀.Contains (⊤_ Scheme.{u})}
      {x y : StacksBridge.ToBigFppfObj B₀ (⊤_ Scheme.{u}) hS 𝒴},
      x.base = y.base → x.fiber ≍ y.fiber → x = y := by
    intro 𝒴 B₀ hS x y hb hf
    obtain ⟨⟨b1, f1⟩, s1⟩ := x
    obtain ⟨⟨b2, f2⟩, s2⟩ := y
    change b1 = b2 at hb
    subst hb
    change f1 ≍ f2 at hf
    have hff : f1 = f2 := eq_of_heq hf
    subst hff
    rfl
  -- The inclusions commute with the functor induced by `pOver` on total categories.
  have key : incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver =
      StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳 := by
    have hobjkey : ∀ a, (incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj a =
        (StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).obj a := by
      intro a
      apply toObj_ext
      · calc ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj a).base
            = (incl𝒰.obj a).base :=
              StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver (incl𝒰.obj a)
          _ = inclTop.obj a.base := hbase𝒰 a
          _ = inclTop.obj ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver).obj a).base :=
              congrArg inclTop.obj
                (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver a).symm
          _ = ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).obj a).base :=
              (hbase𝒳 _).symm
      · exact HEq.trans (StacksBridge.toBigFppfFunctor_obj_fiber B' (⊤_ Scheme.{u}) hSB' pOver
            (incl𝒰.obj a))
          (HEq.trans (heq_app_obj
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
              (hfiber𝒰 a))
            (HEq.trans (StacksBridge.toBigFppfFunctor_obj_fiber B (⊤_ Scheme.{u}) hSB pOver a).symm
              (hfiber𝒳 _).symm))
    refine CategoryTheory.Functor.ext hobjkey (fun a b f => ?_)
    have hmfbase : ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver).map f).base ≍
        f.base := by
      rw [StacksBridge.toBigFppfFunctor_map_base]
      exact HEq.trans (heq_comp
          (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver a) rfl
          (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b)
          (eqToHom_heq _)
          (heq_comp rfl rfl
            (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b)
            HEq.rfl (eqToHom_heq3 rfl
              (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b)
              (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b).symm rfl)))
        (heq_of_eq (by simp))
    have hb1 : HEq ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).map f).base
        (inclTop.map f.base) :=
      HEq.trans (heq_of_eq (StacksBridge.toBigFppfFunctor_map_base B' (⊤_ Scheme.{u}) hSB' pOver
          (incl𝒰.map f)))
        (HEq.trans
          (heq_comp
            ((StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
              (incl𝒰.obj a)).trans (hbase𝒰 a)) (hbase𝒰 a)
            ((StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
              (incl𝒰.obj b)).trans (hbase𝒰 b))
            (eqToHom_heq3
              ((StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
                (incl𝒰.obj a)).trans (hbase𝒰 a)) (hbase𝒰 a)
              (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
                (incl𝒰.obj a)) rfl)
            (heq_comp (hbase𝒰 a) (hbase𝒰 b)
              ((StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
                (incl𝒰.obj b)).trans (hbase𝒰 b))
              (hincl𝒰base f)
              (eqToHom_heq3 (hbase𝒰 b)
                ((StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
                  (incl𝒰.obj b)).trans (hbase𝒰 b))
                (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
                  (incl𝒰.obj b)).symm rfl)))
          (heq_of_eq (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id])))
    have hb2 : HEq (inclTop.map f.base)
        (eqToHom (hbase𝒰 a) ≫ inclTop.map f.base ≫ eqToHom (hbase𝒰 b).symm) :=
      heq_transport (hbase𝒰 a).symm (hbase𝒰 b).symm _
    have hb3 : HEq (eqToHom (hbase𝒰 a) ≫ inclTop.map f.base ≫ eqToHom (hbase𝒰 b).symm)
        (eqToHom (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
              z.base) (hobjkey a)) ≫
            ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).map f).base ≫
            eqToHom (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =>
              z.base) (hobjkey b).symm)) :=
      heq_comp
        (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver (incl𝒰.obj a)).symm
        ((congrArg inclTop.obj
          (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver a)).symm.trans
          (hbase𝒳 _).symm)
        (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver (incl𝒰.obj b)).symm
        (eqToHom_heq3
          (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver (incl𝒰.obj a)).symm
          ((congrArg inclTop.obj
            (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver a)).symm.trans
            (hbase𝒳 _).symm)
          (hbase𝒰 a)
          (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 => z.base)
            (hobjkey a)))
        (heq_comp
          ((congrArg inclTop.obj
            (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver a)).symm.trans
            (hbase𝒳 _).symm)
          ((congrArg inclTop.obj
            (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b)).symm.trans
            (hbase𝒳 _).symm)
          (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver (incl𝒰.obj b)).symm
          (HEq.trans (heq_map inclTop
              (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver a)
              (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b)
              hmfbase).symm (hincl𝒳base _).symm)
          (eqToHom_heq3
            ((congrArg inclTop.obj
              (StacksBridge.toBigFppfFunctor_obj_base B (⊤_ Scheme.{u}) hSB pOver b)).symm.trans
              (hbase𝒳 _).symm)
            (StacksBridge.toBigFppfFunctor_obj_base B' (⊤_ Scheme.{u}) hSB' pOver
              (incl𝒰.obj b)).symm
            (hbase𝒰 b).symm
            (congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 => z.base)
              (hobjkey b).symm)))
    have hb_eq : ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).map f).base =
        (eqToHom (hobjkey a) ≫ (StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).map f ≫
          eqToHom (hobjkey b).symm).base := by
      simp only [StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfHom_eqToHom_base]
      exact eq_of_heq (hb1.trans (hb2.trans hb3))
    apply StacksBridge.ToBigFppfHom.ext
    · apply eq_of_heq
      have step1 : HEq (Pseudofunctor.CoGrothendieck.Hom.fiber
            ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).map f))
          ((pOver.left.app (.mk (op a.base.left.obj))).toFunctor.map f.fiber ≫
            (Cat.Hom.toNatIso (pOver.left.naturality f.base.left.hom.op.toLoc)).hom.app
              b.fiber) :=
        HEq.trans (StacksBridge.toBigFppfFunctor_map_fiber B' (⊤_ Scheme.{u}) hSB' pOver
            (incl𝒰.map f))
          (heq_fibre_comp
            (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
            (heq_app_obj
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
              (hfiber𝒰 a))
            (heq_app_obj
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
              (heq_pullback_obj 𝒰
                (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 b))
                (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
                ((incl𝒰.map f).base.left.hom) f.base.left.hom
                (heq_left_hom (hbase𝒰 a) (hbase𝒰 b) (hincl𝒰base f)) (hfiber𝒰 b)))
            (heq_pullback_obj 𝒳
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 b))
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
              ((incl𝒰.map f).base.left.hom) f.base.left.hom
              (heq_left_hom (hbase𝒰 a) (hbase𝒰 b) (hincl𝒰base f))
              (heq_app_obj
                (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 b))
                (hfiber𝒰 b)))
            _ _
            (heq_app_map
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
              (hfiber𝒰 a)
              (heq_pullback_obj 𝒰
                (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 b))
                (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
                ((incl𝒰.map f).base.left.hom) f.base.left.hom
                (heq_left_hom (hbase𝒰 a) (hbase𝒰 b) (hincl𝒰base f)) (hfiber𝒰 b))
              (hincl𝒰fiber f))
            _ _
            (heq_nat_app
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 b))
              (congrArg (fun U : Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' => U.left.obj) (hbase𝒰 a))
              ((incl𝒰.map f).base.left.hom) f.base.left.hom
              (heq_left_hom (hbase𝒰 a) (hbase𝒰 b) (hincl𝒰base f)) (hfiber𝒰 b)))
      have step2 : HEq ((pOver.left.app (.mk (op a.base.left.obj))).toFunctor.map f.fiber ≫
            (Cat.Hom.toNatIso (pOver.left.naturality f.base.left.hom.op.toLoc)).hom.app b.fiber)
          (((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver).map f).fiber) :=
        (StacksBridge.toBigFppfFunctor_map_fiber B (⊤_ Scheme.{u}) hSB pOver f).symm
      have step3 : HEq (((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver).map f).fiber)
          ((incl𝒳.map ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver).map f)).fiber) :=
        (hincl𝒳fiber _).symm
      have step4a : HEq
          ((incl𝒳.map ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver).map f)).fiber)
          (Pseudofunctor.CoGrothendieck.Hom.fiber
            (eqToHom (hobjkey a) ≫
              (StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).map f ≫
              eqToHom (hobjkey b).symm)) :=
        HEq.symm (HEq.trans
          (fiber_eqToHom_comp_heq (hobjkey a)
            ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).map f ≫
              eqToHom (hobjkey b).symm))
          (fiber_comp_eqToHom_heq
            ((StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳).map f)
            (hobjkey b).symm))
      refine step1.trans (step2.trans (step3.trans ?_))
      refine HEq.trans step4a ?_
      refine HEq.trans (heq_of_eq (Category.comp_id _).symm) ?_
      refine heq_comp rfl ?_ ?_ HEq.rfl
        (eqToHom_heq3 rfl
          (congrArg (fun (k : ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj a).base ⟶ ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj b).base) => ((Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' (⊤_ Scheme.{u}) hSB')).map k.op.toLoc).toFunctor.obj
            ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj b).fiber)
            hb_eq.symm) rfl _)
      · rfl
      · exact congrArg (fun (k : ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj a).base ⟶ ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj b).base) => ((Stacks.CategoryTheory.Pseudofunctor.restrict 𝒳.X.toSchPseudofunctor (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' (⊤_ Scheme.{u}) hSB')).map k.op.toLoc).toFunctor.obj
          ((incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver).obj b).fiber)
          hb_eq.symm
    · simp only [StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfHom_eqToHom_base]
      exact eq_of_heq (hb1.trans (hb2.trans hb3))
  have hcomm : inclTot𝒰 ⋙ pB'map = pBmap ⋙ inclTot𝒳 := by
    have hto : (inclTot𝒰 ⋙ pB'map) ⋙
          StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =
        (pBmap ⋙ inclTot𝒳) ⋙
          StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 := by
      calc (inclTot𝒰 ⋙ pB'map) ⋙
            StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳
          = inclTot𝒰 ⋙ (pB'map ⋙
              StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳) :=
            (CategoryTheory.Functor.assoc _ _ _).symm
        _ = inclTot𝒰 ⋙ (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒰 ⋙
              StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver) := by
            rw [StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_comp_toObj]
        _ = (inclTot𝒰 ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒰) ⋙
              StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver :=
            CategoryTheory.Functor.assoc _ _ _
        _ = (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒰 ⋙ incl𝒰) ⋙
              StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver := by
            rw [hinclTot𝒰comp]
        _ = StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒰 ⋙
              (incl𝒰 ⋙ StacksBridge.toBigFppfFunctor B' (⊤_ Scheme.{u}) hSB' pOver) :=
            CategoryTheory.Functor.assoc _ _ _
        _ = StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒰 ⋙
              (StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver ⋙ incl𝒳) := by
            rw [key]
        _ = (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒰 ⋙
              StacksBridge.toBigFppfFunctor B (⊤_ Scheme.{u}) hSB pOver) ⋙ incl𝒳 :=
            (CategoryTheory.Functor.assoc _ _ _).symm
        _ = (pBmap ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳) ⋙
              incl𝒳 := by
            rw [StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_comp_toObj]
        _ = pBmap ⋙ (inclTot𝒳 ⋙
              StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳) := by
            rw [hinclTot𝒳comp]
            exact CategoryTheory.Functor.assoc _ _ _
        _ = (pBmap ⋙ inclTot𝒳) ⋙
              StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 :=
            CategoryTheory.Functor.assoc _ _ _
    refine CategoryTheory.Functor.ext (fun a => ?_) (fun a b f => ?_)
    · calc (inclTot𝒰 ⋙ pB'map).obj a
          = StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB'
              ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
                ((inclTot𝒰 ⋙ pB'map).obj a)) :=
            (StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
              B' (⊤_ Scheme.{u}) hSB' _).symm
        _ = StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB'
              ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
                ((pBmap ⋙ inclTot𝒳).obj a)) :=
            congrArg _ (Functor.congr_obj hto a)
        _ = (pBmap ⋙ inclTot𝒳).obj a :=
            StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
              B' (⊤_ Scheme.{u}) hSB' _
    · apply (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map_injective
      simp only [Functor.map_comp, eqToHom_map]
      exact Functor.congr_hom hto f
  -- The vertical isomorphism between the two points over the smaller site, from their
  -- agreement at the terminal object of the slice over `T`.
  set siteBhom := (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom with hsiteBhom
  set siteB'hom := (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom with hsiteB'hom
  set pA : Over (B.obj hT) ⥤ Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' :=
    inclT ⋙ Over.map siteB'hom with hpAdef
  have hp𝒳B'fib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p𝒳B') := by
    rw [hp𝒳B', StacksBridge.toCatFiberedInGroupoids_val]
    exact StacksBridge.toBigFppfProj_isFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳
  have hθ0obj : y'.obj (inclT.obj (Over.mk (𝟙 (B.obj hT)))) =
      inclTot𝒳.obj (y.obj (Over.mk (𝟙 (B.obj hT)))) := by
    calc y'.obj (inclT.obj (Over.mk (𝟙 (B.obj hT))))
        = StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB'
            ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
              (y'.obj (inclT.obj (Over.mk (𝟙 (B.obj hT)))))) :=
          (StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
            B' (⊤_ Scheme.{u}) hSB' _).symm
      _ = StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB'
            ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
              (inclTot𝒳.obj (y.obj (Over.mk (𝟙 (B.obj hT)))))) := by
          congr 1
          have hcomp : (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
                (inclTot𝒳.obj (y.obj (Over.mk (𝟙 (B.obj hT))))) =
              incl𝒳.obj ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).obj
                (y.obj (Over.mk (𝟙 (B.obj hT))))) :=
            Functor.congr_obj hinclTot𝒳comp _
          have hb2 : (Over.map siteB'hom).obj (inclT.obj (Over.mk (𝟙 (B.obj hT)))) =
              inclTop.obj ((Over.map siteBhom).obj (Over.mk (𝟙 (B.obj hT)))) :=
            Functor.congr_obj hTF _
          rw [hylink' (inclT.obj (Over.mk (𝟙 (B.obj hT)))), hcomp,
            hylink (Over.mk (𝟙 (B.obj hT))),
            StacksBridge.mrPointFunctor_obj B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
              (Limits.terminal.from T) t𝒳 ht𝒳 (inclT.obj (Over.mk (𝟙 (B.obj hT)))),
            StacksBridge.mrPointFunctor_obj B (⊤_ Scheme.{u}) hSB 𝒳 hT
              (Limits.terminal.from T) t𝒳 ht𝒳 (Over.mk (𝟙 (B.obj hT))), hincl𝒳obj]
          apply toObj_ext
          · exact Functor.congr_obj hTF _
          · exact HEq.rfl
      _ = inclTot𝒳.obj (y.obj (Over.mk (𝟙 (B.obj hT)))) :=
          StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
            B' (⊤_ Scheme.{u}) hSB' _
  have hθ0lift : p𝒳B'.IsHomLift (𝟙 (pA.obj (Over.mk (𝟙 (B.obj hT)))))
      (eqToHom hθ0obj : y'.obj (inclT.obj (Over.mk (𝟙 (B.obj hT)))) ⟶
        inclTot𝒳.obj (y.obj (Over.mk (𝟙 (B.obj hT))))) := by
    refine IsHomLift.of_fac' p𝒳B' _ _ (Functor.congr_obj hy' _) ?_ ?_
    · calc p𝒳B'.obj (inclTot𝒳.obj (y.obj (Over.mk (𝟙 (B.obj hT)))))
          = inclTop.obj (p𝒳B.obj (y.obj (Over.mk (𝟙 (B.obj hT))))) :=
            Functor.congr_obj inclTot𝒳_base _
        _ = inclTop.obj ((Over.map siteBhom).obj (Over.mk (𝟙 (B.obj hT)))) :=
            congrArg inclTop.obj (Functor.congr_obj hy _)
        _ = (Over.map siteB'hom).obj (inclT.obj (Over.mk (𝟙 (B.obj hT)))) :=
            (Functor.congr_obj hTF _).symm
        _ = pA.obj (Over.mk (𝟙 (B.obj hT))) := rfl
    · rw [eqToHom_map]
      simp only [Category.id_comp, Category.comp_id, eqToHom_trans]
  have hF1 : ∀ {a b : Over (B.obj hT)} (k : a ⟶ b),
      p𝒳B'.IsHomLift (pA.map k) ((inclT ⋙ y').map k) := by
    intro a b k
    refine IsHomLift.of_fac' p𝒳B' (pA.map k) ((inclT ⋙ y').map k)
      (Functor.congr_obj hy' _) (Functor.congr_obj hy' _) ?_
    exact Functor.congr_hom hy' (inclT.map k)
  have hfunctor : (y ⋙ inclTot𝒳) ⋙ p𝒳B' = inclT ⋙ Over.map siteB'hom := by
    calc (y ⋙ inclTot𝒳) ⋙ p𝒳B' = y ⋙ (inclTot𝒳 ⋙ p𝒳B') :=
          (CategoryTheory.Functor.assoc _ _ _).symm
      _ = y ⋙ (p𝒳B ⋙ inclTop) := by rw [inclTot𝒳_base]
      _ = (y ⋙ p𝒳B) ⋙ inclTop := (CategoryTheory.Functor.assoc _ _ _).symm
      _ = Over.map siteBhom ⋙ inclTop := by rw [hy]
      _ = inclT ⋙ Over.map siteB'hom := hTF.symm
  have hF2 : ∀ {a b : Over (B.obj hT)} (k : a ⟶ b),
      p𝒳B'.IsHomLift (pA.map k) ((y ⋙ inclTot𝒳).map k) := by
    intro a b k
    refine IsHomLift.of_fac' p𝒳B' (pA.map k) ((y ⋙ inclTot𝒳).map k)
      (Functor.congr_obj hfunctor a) (Functor.congr_obj hfunctor b) ?_
    exact Functor.congr_hom hfunctor k
  obtain ⟨θ, hθ⟩ := exists_verticalIso_of_isTerminal hp𝒳B'fib hF1 hF2
    (T := Over.mk (𝟙 (B.obj hT)))
    (Over.mkIdTerminal (X := B.obj hT))
    (eqToHom hθ0obj) hθ0lift
  -- Cancellation of `eqToHom` against its inverse.
  have eqToHom_symm_comp : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C} (e : X = Y),
      eqToHom e.symm ≫ eqToHom e = 𝟙 Y := by
    intro C _ X Y e
    cases e
    simp
  have eqToHom_comp_symm : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C} (e : X = Y),
      eqToHom e ≫ eqToHom e.symm = 𝟙 X := by
    intro C _ X Y e
    cases e
    simp
  have eqToIso_hom : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C} (p : X = Y),
      (eqToIso p).hom = eqToHom p := fun p => rfl
  have eqToIso_inv : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C} (p : X = Y),
      (eqToIso p).inv = eqToHom p.symm := fun p => rfl
  -- The given `K` agrees with the site inclusion `inclT` up to the object equalities
  -- `hInclK`: on morphisms the two differ only by conjugation by `eqToHom`.
  have hKincl' : ∀ {x y : Over (B.obj hT)} (f : x ⟶ y),
      inclT.map f = eqToHom (hInclK x) ≫ K.map f ≫ eqToHom (hInclK y).symm := by
    intro x y f
    have hleft_hom : ∀ {X Y : B'.Schemes} (e : X = Y),
        (eqToHom e).hom = eqToHom (congrArg (fun U : B'.Schemes => U.obj) e) := by
      intro X Y e
      cases e
      simp
    ext
    rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left,
      InducedCategory.comp_hom, InducedCategory.comp_hom, hleft_hom, hleft_hom]
    exact transport_eq (congrArg (fun W : Over (B'.obj hT') => W.left.obj) (hInclK x))
      (congrArg (fun W : Over (B'.obj hT') => W.left.obj) (hInclK y)) _ _ (hKmap f).symm
  -- The comparison functor from the `B`-fibre product to the base pullback along `K` of the
  -- `B'`-fibre product: an object `(U, x, w, φ)` goes to `x` together with the object of the
  -- `B'`-fibre product whose comparison isomorphism is `θ` followed by `φ` under the inclusions.
  let Φ : Stacks.CategoryTheory.TwoFibreProductOver (Over.map siteBhom) p𝒰B p𝒳B y pBmap ⥤
      Stacks.CategoryTheory.BasedCategory.BasePullbackObj K
        (CategoryTheory.BasedCategory.ofFunctor
          (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map siteB'hom) p𝒰B' p𝒳B' y' pB'map)) :=
    { obj := fun P => ⟨P.x,
        { base := inclTop.obj P.base
          x := inclT.obj P.x
          y := inclTot𝒰.obj P.y
          hx := (Functor.congr_obj hTF P.x).trans (congrArg inclTop.obj P.hx)
          hy := (Functor.congr_obj inclTot𝒰_base P.y).trans (congrArg inclTop.obj P.hy)
          iso := asIso (θ.hom.app P.x) ≪≫ inclTot𝒳.mapIso P.iso ≪≫
            eqToIso (Functor.congr_obj hcomm P.y).symm
          vertical := by
            have hvθ : p𝒳B'.IsHomLift (𝟙 (inclTop.obj P.base)) (θ.hom.app P.x) := by
              have h1 := hθ P.x
              rwa [show pA.obj P.x = inclTop.obj P.base from
                (Functor.congr_obj hTF P.x).trans (congrArg inclTop.obj P.hx)] at h1
            have hvmap : p𝒳B'.IsHomLift (𝟙 (inclTop.obj P.base))
                (inclTot𝒳.map P.iso.hom) := by
              have h2 := transfer inclTot𝒳_base (𝟙 P.base) P.iso.hom P.vertical
              simpa using h2
            have hveq : p𝒳B'.IsHomLift (𝟙 (inclTop.obj P.base))
                (eqToHom (Functor.congr_obj hcomm P.y).symm) := by
              refine IsHomLift.of_fac' p𝒳B' _ _ ?_ ?_ ?_
              · exact (Functor.congr_obj inclTot𝒳_base _).trans
                  (congrArg inclTop.obj ((Functor.congr_obj hpBmap_comp _).trans P.hy))
              · exact (Functor.congr_obj hpB'map_comp _).trans
                  ((Functor.congr_obj inclTot𝒰_base _).trans (congrArg inclTop.obj P.hy))
              · simp only [eqToHom_map, Category.id_comp, eqToHom_trans]
            haveI := hvθ
            haveI := hvmap
            haveI := hveq
            have hcomp : p𝒳B'.IsHomLift
                (𝟙 (inclTop.obj P.base) ≫ 𝟙 (inclTop.obj P.base) ≫
                  𝟙 (inclTop.obj P.base))
                (θ.hom.app P.x ≫ inclTot𝒳.map P.iso.hom ≫
                  eqToHom (Functor.congr_obj hcomm P.y).symm) := by
              infer_instance
            simpa using hcomp },
        hInclK P.x⟩
      map := fun {P Q} f => ⟨f.a,
        { hbase := inclTop.map f.hbase
          a := inclT.map f.a
          b := inclTot𝒰.map f.b
          ha := transfer hTF f.hbase f.a f.ha
          hb := transfer inclTot𝒰_base f.hbase f.b f.hb
          w := by
            have hnat := θ.hom.naturality f.a
            simp only [Functor.comp_map] at hnat
            have hch := Functor.congr_hom hcomm f.b
            simp only [Functor.comp_map] at hch
            have hcancel : (θ.hom.app P.x ≫ inclTot𝒳.map P.iso.hom ≫
                  eqToHom (Functor.congr_obj hcomm P.y).symm) ≫
                pB'map.map (inclTot𝒰.map f.b) =
                θ.hom.app P.x ≫ inclTot𝒳.map P.iso.hom ≫
                  inclTot𝒳.map (pBmap.map f.b) ≫
                    eqToHom (Functor.congr_obj hcomm Q.y).symm := by
              rw [hch,
                Category.assoc (θ.hom.app P.x)
                  (inclTot𝒳.map P.iso.hom ≫ eqToHom (Functor.congr_obj hcomm P.y).symm)
                  (eqToHom (Functor.congr_obj hcomm P.y) ≫ inclTot𝒳.map (pBmap.map f.b) ≫
                    eqToHom (Functor.congr_obj hcomm Q.y).symm),
                Category.assoc (inclTot𝒳.map P.iso.hom)
                  (eqToHom (Functor.congr_obj hcomm P.y).symm)
                  (eqToHom (Functor.congr_obj hcomm P.y) ≫ inclTot𝒳.map (pBmap.map f.b) ≫
                    eqToHom (Functor.congr_obj hcomm Q.y).symm),
                ← Category.assoc (eqToHom (Functor.congr_obj hcomm P.y).symm)
                  (eqToHom (Functor.congr_obj hcomm P.y))
                  (inclTot𝒳.map (pBmap.map f.b) ≫
                    eqToHom (Functor.congr_obj hcomm Q.y).symm),
                eqToHom_symm_comp, Category.id_comp]
            show y'.map (inclT.map f.a) ≫
                (θ.hom.app Q.x ≫ inclTot𝒳.map Q.iso.hom ≫
                  eqToHom (Functor.congr_obj hcomm Q.y).symm) =
              (θ.hom.app P.x ≫ inclTot𝒳.map P.iso.hom ≫
                  eqToHom (Functor.congr_obj hcomm P.y).symm) ≫
                pB'map.map (inclTot𝒰.map f.b)
            calc y'.map (inclT.map f.a) ≫
                  (θ.hom.app Q.x ≫ inclTot𝒳.map Q.iso.hom ≫
                    eqToHom (Functor.congr_obj hcomm Q.y).symm)
                = θ.hom.app P.x ≫ inclTot𝒳.map (y.map f.a) ≫ inclTot𝒳.map Q.iso.hom ≫
                    eqToHom (Functor.congr_obj hcomm Q.y).symm := by
                  rw [← Category.assoc (y'.map (inclT.map f.a)) (θ.hom.app Q.x)
                    (inclTot𝒳.map Q.iso.hom ≫ eqToHom (Functor.congr_obj hcomm Q.y).symm),
                    hnat]
                  simp only [Category.assoc]
              _ = θ.hom.app P.x ≫ inclTot𝒳.map P.iso.hom ≫
                    inclTot𝒳.map (pBmap.map f.b) ≫
                      eqToHom (Functor.congr_obj hcomm Q.y).symm := by
                  rw [← Category.assoc (inclTot𝒳.map (y.map f.a)) (inclTot𝒳.map Q.iso.hom)
                    (eqToHom (Functor.congr_obj hcomm Q.y).symm), ← inclTot𝒳.map_comp, f.w,
                    inclTot𝒳.map_comp]
                  simp only [Category.assoc]
              _ = (θ.hom.app P.x ≫ inclTot𝒳.map P.iso.hom ≫
                    eqToHom (Functor.congr_obj hcomm P.y).symm) ≫
                    pB'map.map (inclTot𝒰.map f.b) := hcancel.symm },
        by
          refine IsHomLift.of_fac' _ _ _ (hInclK P.x) (hInclK Q.x) ?_
          exact hKincl' f.a⟩
      map_id := by
        intro P
        apply Stacks.CategoryTheory.BasedCategory.BasePullbackObj.hom_ext
        · rfl
        · apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
          · show inclT.map (𝟙 P.x) = 𝟙 (inclT.obj P.x)
            exact inclT.map_id P.x
          · show inclTot𝒰.map (𝟙 P.y) = 𝟙 (inclTot𝒰.obj P.y)
            exact inclTot𝒰.map_id P.y
      map_comp := by
        intro P Q R f g
        apply Stacks.CategoryTheory.BasedCategory.BasePullbackObj.hom_ext
        · rfl
        · apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
          · show inclT.map (f.a ≫ g.a) = inclT.map f.a ≫ inclT.map g.a
            exact inclT.map_comp f.a g.a
          · show inclTot𝒰.map (f.b ≫ g.b) = inclTot𝒰.map f.b ≫ inclTot𝒰.map g.b
            exact inclTot𝒰.map_comp f.b g.b }
  have hΦfaith : Φ.Faithful := by
    haveI := hTFaithful
    haveI := hinclTot𝒰faithful
    constructor
    intro P Q f g h
    have hhom := congrArg Stacks.CategoryTheory.BasedCategory.BasePullbackObj.Hom.hom h
    have ha : inclT.map f.a = inclT.map g.a := congrArg Stacks.CategoryTheory.TwoFibreProductOver.Hom.a hhom
    have hb : inclTot𝒰.map f.b = inclTot𝒰.map g.b := congrArg Stacks.CategoryTheory.TwoFibreProductOver.Hom.b hhom
    exact Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext' (inclT.map_injective ha) (inclTot𝒰.map_injective hb)
  have hΦfull : Φ.Full := by
    haveI := hTFull
    haveI := hTFaithful
    haveI := hTopFaithful
    haveI := hinclTot𝒰full
    haveI := hinclTot𝒰faithful
    haveI := hinclTot𝒳faithful
    constructor
    intro P Q ψ
    have := ψ.hom.ha
    have := ψ.hom.hb
    obtain ⟨a₀, ha₀⟩ := inclT.map_surjective ψ.hom.a
    obtain ⟨b₀, hb₀⟩ := inclTot𝒰.map_surjective ψ.hom.b
    obtain ⟨hbase₀, hhbase₀⟩ := inclTop.map_surjective ψ.hom.hbase
    have haψ : a₀ = ψ.base := by
      apply inclT.map_injective
      rw [ha₀]
      haveI : (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map siteB'hom) p𝒰B' p𝒳B' y' pB'map).IsHomLift
          (K.map ψ.base) ψ.hom := ψ.isHomLift
      have hfac : ψ.hom.a =
          eqToHom (hInclK P.x) ≫ K.map ψ.base ≫ eqToHom (hInclK Q.x).symm :=
        IsHomLift.fac' (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map siteB'hom) p𝒰B' p𝒳B' y' pB'map)
          (K.map ψ.base) ψ.hom
      rw [hfac, ← hKincl' ψ.base]
    have h1 : inclTop.map (p𝒰B.map b₀) =
        eqToHom (Functor.congr_obj inclTot𝒰_base P.y).symm ≫ p𝒰B'.map ψ.hom.b ≫
          eqToHom (Functor.congr_obj inclTot𝒰_base Q.y) := by
      have hch := Functor.congr_hom inclTot𝒰_base b₀
      simp only [Functor.comp_map] at hch
      rw [hb₀] at hch
      calc inclTop.map (p𝒰B.map b₀)
          = eqToHom (Functor.congr_obj inclTot𝒰_base P.y).symm ≫
              (eqToHom (Functor.congr_obj inclTot𝒰_base P.y) ≫ inclTop.map (p𝒰B.map b₀) ≫
                eqToHom (Functor.congr_obj inclTot𝒰_base Q.y).symm) ≫
                eqToHom (Functor.congr_obj inclTot𝒰_base Q.y) := by
            rw [← Category.assoc (eqToHom (Functor.congr_obj inclTot𝒰_base P.y).symm)
                  (eqToHom (Functor.congr_obj inclTot𝒰_base P.y) ≫
                    inclTop.map (p𝒰B.map b₀) ≫ eqToHom (Functor.congr_obj inclTot𝒰_base Q.y).symm)
                  (eqToHom (Functor.congr_obj inclTot𝒰_base Q.y)),
                ← Category.assoc (eqToHom (Functor.congr_obj inclTot𝒰_base P.y).symm)
                  (eqToHom (Functor.congr_obj inclTot𝒰_base P.y))
                  (inclTop.map (p𝒰B.map b₀) ≫ eqToHom (Functor.congr_obj inclTot𝒰_base Q.y).symm),
                eqToHom_symm_comp, Category.id_comp,
                Category.assoc (inclTop.map (p𝒰B.map b₀))
                  (eqToHom (Functor.congr_obj inclTot𝒰_base Q.y).symm)
                  (eqToHom (Functor.congr_obj inclTot𝒰_base Q.y)),
                eqToHom_symm_comp, Category.comp_id]
        _ = eqToHom (Functor.congr_obj inclTot𝒰_base P.y).symm ≫ p𝒰B'.map ψ.hom.b ≫
              eqToHom (Functor.congr_obj inclTot𝒰_base Q.y) := by
            rw [hch]
    have h2 : inclTop.map ((Over.map siteBhom).map a₀) =
        eqToHom (Functor.congr_obj hTF P.x).symm ≫ (Over.map siteB'hom).map ψ.hom.a ≫
          eqToHom (Functor.congr_obj hTF Q.x) := by
      have hch : (Over.map siteB'hom).map (inclT.map a₀) =
          eqToHom (Functor.congr_obj hTF P.x) ≫ inclTop.map ((Over.map siteBhom).map a₀) ≫
            eqToHom (Functor.congr_obj hTF Q.x).symm :=
        Functor.congr_hom hTF a₀
      rw [ha₀] at hch
      calc inclTop.map ((Over.map siteBhom).map a₀)
          = eqToHom (Functor.congr_obj hTF P.x).symm ≫
              (eqToHom (Functor.congr_obj hTF P.x) ≫ inclTop.map ((Over.map siteBhom).map a₀) ≫
                eqToHom (Functor.congr_obj hTF Q.x).symm) ≫
                eqToHom (Functor.congr_obj hTF Q.x) := by
            rw [← Category.assoc (eqToHom (Functor.congr_obj hTF P.x).symm)
                  (eqToHom (Functor.congr_obj hTF P.x) ≫
                    inclTop.map ((Over.map siteBhom).map a₀) ≫
                    eqToHom (Functor.congr_obj hTF Q.x).symm)
                  (eqToHom (Functor.congr_obj hTF Q.x)),
                ← Category.assoc (eqToHom (Functor.congr_obj hTF P.x).symm)
                  (eqToHom (Functor.congr_obj hTF P.x))
                  (inclTop.map ((Over.map siteBhom).map a₀) ≫
                    eqToHom (Functor.congr_obj hTF Q.x).symm),
                eqToHom_symm_comp, Category.id_comp,
                Category.assoc (inclTop.map ((Over.map siteBhom).map a₀))
                  (eqToHom (Functor.congr_obj hTF Q.x).symm)
                  (eqToHom (Functor.congr_obj hTF Q.x)),
                eqToHom_symm_comp, Category.comp_id]
        _ = eqToHom (Functor.congr_obj hTF P.x).symm ≫ (Over.map siteB'hom).map ψ.hom.a ≫
              eqToHom (Functor.congr_obj hTF Q.x) := by
            rw [hch]
    have hbase' : eqToHom P.hy.symm ≫ p𝒰B.map b₀ ≫ eqToHom Q.hy =
        eqToHom P.hx.symm ≫ (Over.map siteBhom).map a₀ ≫ eqToHom Q.hx := by
      apply inclTop.map_injective
      have hfacb := IsHomLift.fac' p𝒰B' ψ.hom.hbase ψ.hom.b
      have hfaca := IsHomLift.fac' (Over.map siteB'hom) ψ.hom.hbase ψ.hom.a
      simp only [inclTop.map_comp, eqToHom_map]
      rw [h1, h2, hfacb, hfaca]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hψw : y'.map ψ.hom.a ≫
          (θ.hom.app Q.x ≫ inclTot𝒳.map Q.iso.hom ≫
            eqToHom (Functor.congr_obj hcomm Q.y).symm) =
        (θ.hom.app P.x ≫ inclTot𝒳.map P.iso.hom ≫
            eqToHom (Functor.congr_obj hcomm P.y).symm) ≫ pB'map.map ψ.hom.b := ψ.hom.w
    have hL : θ.inv.app P.x ≫ (y'.map ψ.hom.a ≫
          (θ.hom.app Q.x ≫ inclTot𝒳.map Q.iso.hom ≫
            eqToHom (Functor.congr_obj hcomm Q.y).symm)) =
        inclTot𝒳.map (y.map a₀) ≫ inclTot𝒳.map Q.iso.hom ≫
          eqToHom (Functor.congr_obj hcomm Q.y).symm := by
      have hnat' := θ.inv.naturality a₀
      simp only [Functor.comp_map] at hnat'
      calc θ.inv.app P.x ≫ (y'.map ψ.hom.a ≫
              (θ.hom.app Q.x ≫ inclTot𝒳.map Q.iso.hom ≫
                eqToHom (Functor.congr_obj hcomm Q.y).symm))
          = (θ.inv.app P.x ≫ y'.map (inclT.map a₀)) ≫
              (θ.hom.app Q.x ≫ inclTot𝒳.map Q.iso.hom ≫
                eqToHom (Functor.congr_obj hcomm Q.y).symm) := by
            rw [← ha₀,
              ← Category.assoc (θ.inv.app P.x) (y'.map (inclT.map a₀))
                (θ.hom.app Q.x ≫ inclTot𝒳.map Q.iso.hom ≫
                  eqToHom (Functor.congr_obj hcomm Q.y).symm)]
        _ = (inclTot𝒳.map (y.map a₀) ≫ θ.inv.app Q.x) ≫
              (θ.hom.app Q.x ≫ inclTot𝒳.map Q.iso.hom ≫
                eqToHom (Functor.congr_obj hcomm Q.y).symm) := by
            rw [← hnat']
        _ = inclTot𝒳.map (y.map a₀) ≫ inclTot𝒳.map Q.iso.hom ≫
              eqToHom (Functor.congr_obj hcomm Q.y).symm := by
            rw [Category.assoc (inclTot𝒳.map (y.map a₀)) (θ.inv.app Q.x)
                (θ.hom.app Q.x ≫ inclTot𝒳.map Q.iso.hom ≫
                  eqToHom (Functor.congr_obj hcomm Q.y).symm),
              ← Category.assoc (θ.inv.app Q.x) (θ.hom.app Q.x)
                (inclTot𝒳.map Q.iso.hom ≫ eqToHom (Functor.congr_obj hcomm Q.y).symm),
              Iso.inv_hom_id_app θ Q.x, Category.id_comp]
    have hR : θ.inv.app P.x ≫
          ((θ.hom.app P.x ≫ inclTot𝒳.map P.iso.hom ≫
              eqToHom (Functor.congr_obj hcomm P.y).symm) ≫ pB'map.map ψ.hom.b) =
        inclTot𝒳.map P.iso.hom ≫ inclTot𝒳.map (pBmap.map b₀) ≫
          eqToHom (Functor.congr_obj hcomm Q.y).symm := by
      have hch := Functor.congr_hom hcomm b₀
      simp only [Functor.comp_map] at hch
      calc θ.inv.app P.x ≫
            ((θ.hom.app P.x ≫ inclTot𝒳.map P.iso.hom ≫
                eqToHom (Functor.congr_obj hcomm P.y).symm) ≫ pB'map.map ψ.hom.b)
          = (inclTot𝒳.map P.iso.hom ≫ eqToHom (Functor.congr_obj hcomm P.y).symm) ≫
              pB'map.map (inclTot𝒰.map b₀) := by
            rw [← hb₀,
              ← Category.assoc (θ.inv.app P.x)
                (θ.hom.app P.x ≫ inclTot𝒳.map P.iso.hom ≫
                  eqToHom (Functor.congr_obj hcomm P.y).symm)
                (pB'map.map (inclTot𝒰.map b₀)),
              ← Category.assoc (θ.inv.app P.x) (θ.hom.app P.x)
                (inclTot𝒳.map P.iso.hom ≫ eqToHom (Functor.congr_obj hcomm P.y).symm),
              Iso.inv_hom_id_app θ P.x, Category.id_comp]
        _ = inclTot𝒳.map P.iso.hom ≫ inclTot𝒳.map (pBmap.map b₀) ≫
              eqToHom (Functor.congr_obj hcomm Q.y).symm := by
            rw [hch,
              Category.assoc (inclTot𝒳.map P.iso.hom)
                (eqToHom (Functor.congr_obj hcomm P.y).symm)
                (eqToHom (Functor.congr_obj hcomm P.y) ≫ inclTot𝒳.map (pBmap.map b₀) ≫
                  eqToHom (Functor.congr_obj hcomm Q.y).symm),
              ← Category.assoc (eqToHom (Functor.congr_obj hcomm P.y).symm)
                (eqToHom (Functor.congr_obj hcomm P.y))
                (inclTot𝒳.map (pBmap.map b₀) ≫ eqToHom (Functor.congr_obj hcomm Q.y).symm),
              eqToHom_symm_comp, Category.id_comp]
    refine ⟨Stacks.CategoryTheory.TwoFibreProductOver.Hom.mk' a₀ b₀ hbase' ?_, ?_⟩
    · apply inclTot𝒳.map_injective
      rw [inclTot𝒳.map_comp, inclTot𝒳.map_comp]
      have hθψ := congrArg (fun φ => θ.inv.app P.x ≫ φ) hψw
      rw [hL, hR] at hθψ
      simp only [← Category.assoc] at hθψ
      exact (cancel_mono (eqToHom (Functor.congr_obj hcomm Q.y).symm)).mp hθψ
    · apply Stacks.CategoryTheory.BasedCategory.BasePullbackObj.hom_ext
      · exact haψ
      · apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
        · exact ha₀
        · exact hb₀
  have hΦess : Φ.EssSurj := by
    haveI := hinclTot𝒳full
    haveI := hinclTot𝒳faithful
    haveI := hinclTot𝒰full
    haveI := hinclTot𝒰faithful
    constructor
    intro Z
    set a' := (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒰).obj
      Z.obj.y with ha'def
    set baseB := (Over.map siteBhom).obj Z.base with hbaseBdef
    have hbaseEq : Z.obj.base = inclTop.obj baseB := by
      calc Z.obj.base = (Over.map siteB'hom).obj Z.obj.x := Z.obj.hx.symm
        _ = (Over.map siteB'hom).obj (K.obj Z.base) :=
            congrArg _ (show Z.obj.x = K.obj Z.base from Z.over)
        _ = (Over.map siteB'hom).obj (inclT.obj Z.base) :=
            congrArg _ (hInclK Z.base).symm
        _ = inclTop.obj baseB := Functor.congr_obj hTF Z.base
    have ha'base : a'.base = inclTop.obj baseB := by
      have h1 : a'.base = p𝒰B'.obj Z.obj.y :=
        (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B' (⊤_ Scheme.{u}) hSB'
          Z.obj.y).symm
      rw [h1, Z.obj.hy, hbaseEq]
    have hex𝒰 : ∃ c : StacksBridge.ToBigFppfObj B (⊤_ Scheme.{u}) hSB 𝒰,
        c.base = baseB ∧ incl𝒰.obj c = a' := by
      obtain ⟨⟨b', f'⟩, s'⟩ := a'
      have hb : b' = inclTop.obj baseB := ha'base
      subst hb
      refine ⟨⟨⟨baseB, f'⟩, ?_⟩, rfl, ?_⟩
      · exact s'.trans (Limits.terminal.hom_ext _ _)
      · exact hincl𝒰obj _
    obtain ⟨c, hcbase, hcincl⟩ := hex𝒰
    set ctot := StacksBridge.toCatFiberedInGroupoidsObj B (⊤_ Scheme.{u}) hSB c with hctotdef
    have hctotbase : p𝒰B.obj ctot = baseB :=
      (StacksBridge.toCatFiberedInGroupoids_p_obj B (⊤_ Scheme.{u}) hSB c).trans hcbase
    have hcinclTot : inclTot𝒰.obj ctot = Z.obj.y := by
      have h1 : (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒰).obj
            (inclTot𝒰.obj ctot) = a' := by
        calc (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒰).obj
              (inclTot𝒰.obj ctot)
            = incl𝒰.obj ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒰).obj
                ctot) := Functor.congr_obj hinclTot𝒰comp ctot
          _ = incl𝒰.obj c :=
              congrArg incl𝒰.obj
                (StacksBridge.toCatFiberedInGroupoidsToObj_obj B (⊤_ Scheme.{u}) hSB c)
          _ = a' := hcincl
      have h2 := congrArg (StacksBridge.toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB') h1
      rw [ha'def, StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj,
        StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj] at h2
      exact h2
    set i0 : inclTot𝒳.obj (y.obj Z.base) ≅ inclTot𝒳.obj (pBmap.obj ctot) :=
      asIso (θ.inv.app Z.base) ≪≫
        eqToIso (congrArg y'.obj ((hInclK Z.base).trans
          (show K.obj Z.base = Z.obj.x from Z.over.symm))) ≪≫
        Z.obj.iso ≪≫
        (pB'map.mapIso (eqToIso hcinclTot)).symm ≪≫
        eqToIso (Functor.congr_obj hcomm ctot) with hi0def
    set Piso : y.obj Z.base ≅ pBmap.obj ctot :=
      (Functor.FullyFaithful.ofFullyFaithful inclTot𝒳).preimageIso i0 with hPisodef
    have hPisomap_hom : inclTot𝒳.map Piso.hom = i0.hom :=
      (Functor.FullyFaithful.ofFullyFaithful inclTot𝒳).map_preimage i0.hom
    have hdom : p𝒳B.obj (y.obj Z.base) = baseB := Functor.congr_obj hy Z.base
    have hcod : p𝒳B.obj (pBmap.obj ctot) = baseB :=
      (Functor.congr_obj hpBmap_comp ctot).trans hctotbase
    have hi0v : p𝒳B'.IsHomLift (𝟙 (inclTop.obj baseB)) i0.hom := by
      have hf1 : p𝒳B'.IsHomLift (𝟙 (inclTop.obj baseB)) (θ.inv.app Z.base) := by
        haveI := hθ Z.base
        have hθinv : θ.inv.app Z.base = inv (θ.hom.app Z.base) :=
          IsIso.eq_inv_of_hom_inv_id (Iso.hom_inv_id_app θ Z.base)
        have h1 : p𝒳B'.IsHomLift (𝟙 (pA.obj Z.base)) (θ.inv.app Z.base) := by
          rw [hθinv]
          infer_instance
        rwa [show pA.obj Z.base = inclTop.obj baseB from Functor.congr_obj hTF Z.base] at h1
      have hf2 : p𝒳B'.IsHomLift (𝟙 (inclTop.obj baseB))
          (eqToHom (congrArg y'.obj ((hInclK Z.base).trans
            (show K.obj Z.base = Z.obj.x from Z.over.symm)))) := by
        refine IsHomLift.of_fac' p𝒳B' _ _ ?_ ?_ ?_
        · exact (Functor.congr_obj hy' _).trans (Functor.congr_obj hTF Z.base)
        · exact (Functor.congr_obj hy' _).trans (Z.obj.hx.trans hbaseEq)
        · simp only [eqToHom_map, Category.id_comp, eqToHom_trans]
      have hf3 : p𝒳B'.IsHomLift (𝟙 (inclTop.obj baseB)) Z.obj.iso.hom := by
        have h1 := Z.obj.vertical
        rwa [hbaseEq] at h1
      have hf4 : p𝒳B'.IsHomLift (𝟙 (inclTop.obj baseB))
          (pB'map.map (eqToHom hcinclTot.symm)) := by
        refine IsHomLift.of_fac' p𝒳B' _ _ ?_ ?_ ?_
        · exact (Functor.congr_obj hpB'map_comp _).trans (Z.obj.hy.trans hbaseEq)
        · exact (Functor.congr_obj hpB'map_comp _).trans
            ((Functor.congr_obj inclTot𝒰_base _).trans (congrArg inclTop.obj hctotbase))
        · simp only [eqToHom_map, Category.id_comp, eqToHom_trans]
      have hf5 : p𝒳B'.IsHomLift (𝟙 (inclTop.obj baseB))
          (eqToHom (Functor.congr_obj hcomm ctot)) := by
        refine IsHomLift.of_fac' p𝒳B' _ _ ?_ ?_ ?_
        · exact (Functor.congr_obj hpB'map_comp _).trans
            ((Functor.congr_obj inclTot𝒰_base _).trans (congrArg inclTop.obj hctotbase))
        · exact (Functor.congr_obj inclTot𝒳_base _).trans
            (congrArg inclTop.obj ((Functor.congr_obj hpBmap_comp _).trans hctotbase))
        · simp only [eqToHom_map, Category.id_comp, eqToHom_trans]
      haveI := hf1
      haveI := hf2
      haveI := hf3
      haveI := hf4
      haveI := hf5
      have hcomp : p𝒳B'.IsHomLift
          (𝟙 (inclTop.obj baseB) ≫ 𝟙 (inclTop.obj baseB) ≫ 𝟙 (inclTop.obj baseB) ≫
            𝟙 (inclTop.obj baseB) ≫ 𝟙 (inclTop.obj baseB))
          (θ.inv.app Z.base ≫
            eqToHom (congrArg y'.obj ((hInclK Z.base).trans
              (show K.obj Z.base = Z.obj.x from Z.over.symm))) ≫
            Z.obj.iso.hom ≫ pB'map.map (eqToHom hcinclTot.symm) ≫
            eqToHom (Functor.congr_obj hcomm ctot)) := by
        infer_instance
      simpa only [hi0def, Iso.trans_hom, asIso_hom, eqToIso_hom, Iso.symm_hom,
        Functor.mapIso_inv, eqToIso_inv, Category.id_comp] using hcomp
    have hPisov : p𝒳B.IsHomLift (𝟙 baseB) Piso.hom := by
      haveI := hi0v
      refine IsHomLift.of_fac' p𝒳B _ _ hdom hcod ?_
      apply inclTop.map_injective
      have hch' : p𝒳B'.map (inclTot𝒳.map Piso.hom) =
          eqToHom (Functor.congr_obj inclTot𝒳_base (y.obj Z.base)) ≫
            inclTop.map (p𝒳B.map Piso.hom) ≫
            eqToHom (Functor.congr_obj inclTot𝒳_base (pBmap.obj ctot)).symm :=
        Functor.congr_hom inclTot𝒳_base Piso.hom
      have hfac' : p𝒳B'.map i0.hom =
          eqToHom ((Functor.congr_obj inclTot𝒳_base (y.obj Z.base)).trans
            (congrArg inclTop.obj hdom)) ≫ 𝟙 (inclTop.obj baseB) ≫
            eqToHom (((Functor.congr_obj inclTot𝒳_base (pBmap.obj ctot)).trans
              (congrArg inclTop.obj hcod)).symm) :=
        IsHomLift.fac' p𝒳B' _ _
      simp only [inclTop.map_comp, eqToHom_map, inclTop.map_id]
      apply (cancel_mono (eqToHom (Functor.congr_obj inclTot𝒳_base (pBmap.obj ctot)).symm)).mp
      apply (cancel_epi (eqToHom (Functor.congr_obj inclTot𝒳_base (y.obj Z.base)))).mp
      have hkey : eqToHom (Functor.congr_obj inclTot𝒳_base (y.obj Z.base)) ≫
            inclTop.map (p𝒳B.map Piso.hom) ≫
            eqToHom (Functor.congr_obj inclTot𝒳_base (pBmap.obj ctot)).symm =
          eqToHom ((Functor.congr_obj inclTot𝒳_base (y.obj Z.base)).trans
            (congrArg inclTop.obj hdom)) ≫ 𝟙 (inclTop.obj baseB) ≫
            eqToHom (((Functor.congr_obj inclTot𝒳_base (pBmap.obj ctot)).trans
              (congrArg inclTop.obj hcod)).symm) := by
        rw [← hch', hPisomap_hom]
        exact hfac'
      rw [hkey]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    set P : Stacks.CategoryTheory.TwoFibreProductOver (Over.map siteBhom) p𝒰B p𝒳B y pBmap :=
      { base := baseB, x := Z.base, y := ctot, hx := rfl, hy := hctotbase, iso := Piso,
        vertical := hPisov } with hPdef
    refine ⟨P, ⟨?_⟩⟩
    have hi : (Over.map siteB'hom).IsHomLift (𝟙 (inclTop.obj baseB))
        (eqToIso ((hInclK Z.base).trans (show K.obj Z.base = Z.obj.x from Z.over.symm))).hom := by
      refine IsHomLift.of_fac' _ _ _ ?_ ?_ ?_
      · exact Functor.congr_obj hTF Z.base
      · exact Z.obj.hx.trans hbaseEq
      · simp only [eqToIso_hom, eqToHom_map, Category.id_comp, eqToHom_trans]
    have hj : p𝒰B'.IsHomLift (𝟙 (inclTop.obj baseB)) (eqToIso hcinclTot).hom := by
      refine IsHomLift.of_fac' _ _ _ ?_ ?_ ?_
      · exact (Functor.congr_obj inclTot𝒰_base _).trans (congrArg inclTop.obj hctotbase)
      · exact Z.obj.hy.trans hbaseEq
      · simp only [eqToIso_hom, eqToHom_map, Category.id_comp, eqToHom_trans]
    have hw : y'.map (eqToIso ((hInclK Z.base).trans
          (show K.obj Z.base = Z.obj.x from Z.over.symm))).hom ≫ Z.obj.iso.hom =
        (asIso (θ.hom.app Z.base) ≪≫ inclTot𝒳.mapIso Piso ≪≫
          eqToIso (Functor.congr_obj hcomm ctot).symm).hom ≫
          pB'map.map (eqToIso hcinclTot).hom := by
      show y'.map (eqToHom ((hInclK Z.base).trans
            (show K.obj Z.base = Z.obj.x from Z.over.symm))) ≫ Z.obj.iso.hom =
          (θ.hom.app Z.base ≫ inclTot𝒳.map Piso.hom ≫
            eqToHom (Functor.congr_obj hcomm ctot).symm) ≫ pB'map.map (eqToHom hcinclTot)
      rw [eqToHom_map, hPisomap_hom]
      simp only [hi0def, Iso.trans_hom, asIso_hom, eqToIso_hom, Iso.symm_hom,
        Functor.mapIso_inv, eqToIso_inv]
      simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom (Functor.congr_obj hcomm ctot))
          (eqToHom (Functor.congr_obj hcomm ctot).symm) (pB'map.map (eqToHom hcinclTot)),
        eqToHom_comp_symm, Category.id_comp, ← pB'map.map_comp, eqToHom_symm_comp,
        pB'map.map_id, Category.comp_id]
    set J := Stacks.CategoryTheory.TwoFibreProductOver.isoMkVertical (P := (Φ.obj P).obj) (Q := Z.obj)
      (U := inclTop.obj baseB)
      (eqToIso ((hInclK Z.base).trans (show K.obj Z.base = Z.obj.x from Z.over.symm)))
      (eqToIso hcinclTot) hi hj hw with hJdef
    refine ⟨⟨𝟙 Z.base, J.hom, ?_⟩, ⟨𝟙 Z.base, J.inv, ?_⟩, ?_, ?_⟩
    · refine IsHomLift.of_fac' _ _ _ (hInclK Z.base) Z.over ?_
      show (eqToIso ((hInclK Z.base).trans
          (show K.obj Z.base = Z.obj.x from Z.over.symm))).hom =
        eqToHom (hInclK Z.base) ≫ K.map (𝟙 Z.base) ≫ eqToHom Z.over.symm
      rw [K.map_id]
      simp only [eqToIso_hom, Category.id_comp, eqToHom_trans]
      congr 1
    · refine IsHomLift.of_fac' _ _ _ Z.over (hInclK Z.base) ?_
      have hinv_a : J.inv.a =
          (eqToIso ((hInclK Z.base).trans
            (show K.obj Z.base = Z.obj.x from Z.over.symm))).inv := by
        apply (cancel_epi
          ((eqToIso ((hInclK Z.base).trans
            (show K.obj Z.base = Z.obj.x from Z.over.symm))).hom)).mp
        have h1 : (eqToIso ((hInclK Z.base).trans
              (show K.obj Z.base = Z.obj.x from Z.over.symm))).hom ≫
            (eqToIso ((hInclK Z.base).trans
              (show K.obj Z.base = Z.obj.x from Z.over.symm))).inv = 𝟙 _ :=
          Iso.hom_inv_id _
        have h2 : (eqToIso ((hInclK Z.base).trans
              (show K.obj Z.base = Z.obj.x from Z.over.symm))).hom ≫ J.inv.a = 𝟙 _ := by
          have h := congrArg Stacks.CategoryTheory.TwoFibreProductOver.Hom.a J.hom_inv_id
          simp only [hJdef, Stacks.CategoryTheory.TwoFibreProductOver.isoMkVertical, Stacks.CategoryTheory.TwoFibreProductOver.comp_a,
            Stacks.CategoryTheory.TwoFibreProductOver.id_a, Stacks.CategoryTheory.TwoFibreProductOver.isoMk_hom_a] at h
          exact h
        rw [h2, h1]
      have hmap : (CategoryTheory.BasedCategory.ofFunctor
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map siteB'hom) p𝒰B' p𝒳B' y' pB'map)).p.map J.inv =
          J.inv.a := rfl
      rw [hmap, hinv_a, K.map_id]
      simp only [eqToIso_inv, Category.id_comp, eqToHom_trans]
      congr 1
    · apply Stacks.CategoryTheory.BasedCategory.BasePullbackObj.hom_ext
      · rfl
      · exact J.hom_inv_id
    · apply Stacks.CategoryTheory.BasedCategory.BasePullbackObj.hom_ext
      · rfl
      · exact J.inv_hom_id
  have hp𝒰Bfib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p𝒰B) := by
    rw [hp𝒰B, StacksBridge.toCatFiberedInGroupoids_val]
    exact StacksBridge.toBigFppfProj_isFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒰
  have hp𝒳Bfib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p𝒳B) := by
    rw [hp𝒳B, StacksBridge.toCatFiberedInGroupoids_val]
    exact StacksBridge.toBigFppfProj_isFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳
  have hp𝒰B'fib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p𝒰B') := by
    rw [hp𝒰B', StacksBridge.toCatFiberedInGroupoids_val]
    exact StacksBridge.toBigFppfProj_isFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒰
  have hfstB : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map siteBhom) p𝒰B p𝒳B y pBmap)) :=
    Stacks.CategoryTheory.PresheafOfCategories.isFiberedInGroupoids_fst_overMap_of siteBhom
      hp𝒰Bfib hp𝒳Bfib hy hpBmap_comp
  have hfstB' : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map siteB'hom) p𝒰B' p𝒳B' y' pB'map)) :=
    Stacks.CategoryTheory.PresheafOfCategories.isFiberedInGroupoids_fst_overMap_of siteB'hom
      hp𝒰B'fib hp𝒳B'fib hy' hpB'map_comp
  have hBP : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Stacks.CategoryTheory.BasedCategory.basePullback K
      (CategoryTheory.BasedCategory.ofFunctor
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map siteB'hom) p𝒰B' p𝒳B' y' pB'map))).p) :=
    Stacks.CategoryTheory.BasedCategory.isFiberedInGroupoids_basePullback K _ hfstB'
  have hΦcomp : Φ ⋙ (Stacks.CategoryTheory.BasedCategory.basePullback K
        (CategoryTheory.BasedCategory.ofFunctor
          (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map siteB'hom) p𝒰B' p𝒳B' y' pB'map))).p =
      Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map siteBhom) p𝒰B p𝒳B y pBmap := by
    refine CategoryTheory.Functor.ext (fun P => rfl) (fun {P Q} f => ?_)
    simp only [CategoryTheory.Functor.comp_map, Stacks.CategoryTheory.BasedCategory.basePullback_p_map]
    change f.a = eqToHom rfl ≫ f.a ≫ eqToHom rfl
    simp
  exact Stacks.StacksRepresentableCFG.nonempty_equivalenceOver_of_isEquivalence hfstB hBP Φ
    hΦcomp ⟨hΦfaith, hΦfull, hΦess⟩

end HodgeAtoms.Stack
