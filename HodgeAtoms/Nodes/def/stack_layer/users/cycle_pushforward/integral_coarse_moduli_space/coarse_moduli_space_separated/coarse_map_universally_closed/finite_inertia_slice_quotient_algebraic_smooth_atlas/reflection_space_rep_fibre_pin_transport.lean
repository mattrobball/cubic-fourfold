module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
public import StacksFrontier.AlgebraicGeometry.Spaces.ChangeOfBigSiteAlgebraSheaf
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.SerreFunctors.SegmentTriangle
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.EnlargementAboveCardinal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.exists_functor.api
import StacksFrontier.CategoryTheory.FiberedCategory.DiscreteTwoFibreProduct
import StacksFrontier.CategoryTheory.FiberedCategory.Splitting
import TauCeti.CategoryTheory.EqToHom
/-!
# Transport of the comparison alignment to the pin

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin`:
given the automorphism `σ` aligning `E'` with `E0` over `B` and aligning every larger-site
equivalence with `E'` over `B'` (`halign1`, `halign2`), choose a site `C ⊇ B'` containing
`V`, `b` and `π.U` and the equivalence over `C` from `hlarge`; compare first at the chart
point of `π.U`, then pull back along `l` and along `s` inside `C` (naturality of `σ`, the
equality `F(s)(x) = π.a(l)`, and functoriality of the inverse functors on arrows over `s`
and `l`), and convert the resulting isomorphism of strict fibres over `V`.
-/
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The two strong-transformation types agree when their values are heterogeneously equal. -/
private theorem strongTrans_type_eq_of_heq
    {B : Type*} {C : Type*} [Bicategory B] [Bicategory C]
    {F₁ F₂ G₁ G₂ : Pseudofunctor B C}
    {α : Pseudofunctor.StrongTrans F₁ G₁} {β : Pseudofunctor.StrongTrans F₂ G₂}
    (h : HEq α β) :
    Pseudofunctor.StrongTrans F₁ G₁ = Pseudofunctor.StrongTrans F₂ G₂ :=
  h.rec (motive := fun {T} _ _ => Pseudofunctor.StrongTrans F₁ G₁ = T) rfl

/-- After the types agree, casting the first strong transformation recovers the second. -/
private theorem cast_strongTrans_eq
    {B : Type*} {C : Type*} [Bicategory B] [Bicategory C]
    {F₁ F₂ G₁ G₂ : Pseudofunctor B C}
    {α : Pseudofunctor.StrongTrans F₁ G₁} {β : Pseudofunctor.StrongTrans F₂ G₂}
    (h : HEq α β) :
    cast (strongTrans_type_eq_of_heq h) α = β :=
  eq_of_heq ((cast_heq (strongTrans_type_eq_of_heq h) α).trans h)

/-- `map` from a heterogeneous equality of pseudofunctors. -/
private theorem heq_map_of_pseudofunctor_heq
    {B : Type*} {C : Type*} [Bicategory B] [Bicategory C]
    {F G : Pseudofunctor B C} (h : HEq F G) {a b : B} (f : a ⟶ b) :
    HEq (F.map f) (G.map f) := by
  cases h
  rfl

/-- `mapId` from a heterogeneous equality of pseudofunctors. -/
private theorem heq_mapId_of_pseudofunctor_heq
    {B : Type*} {C : Type*} [Bicategory B] [Bicategory C]
    {F G : Pseudofunctor B C} (h : HEq F G) (a : B) :
    HEq (F.mapId a) (G.mapId a) := by
  cases h
  rfl

/-- Object from a heterogeneous equality of pseudofunctors. -/
private theorem heq_obj_of_pseudofunctor_heq
    {B : Type*} {C : Type*} [Bicategory B] [Bicategory C]
    {F G : Pseudofunctor B C} (h : HEq F G) (a : B) :
    HEq (F.obj a) (G.obj a) := by
  cases h
  rfl

/-- Naturality constraint once the strong transformations have the same type. -/
private theorem heq_naturality_of_strongTrans_heq
    {B : Type*} {C : Type*} [Bicategory B] [Bicategory C]
    {F G : Pseudofunctor B C}
    {α β : Pseudofunctor.StrongTrans F G}
    (h : α = β) {a b : B} (f : a ⟶ b) :
    HEq (α.naturality f) (β.naturality f) := by
  subst h
  rfl

/-- Component once the strong transformations have the same type. -/
private theorem heq_app_of_strongTrans_heq
    {B : Type*} {C : Type*} [Bicategory B] [Bicategory C]
    {F G : Pseudofunctor B C}
    {α β : Pseudofunctor.StrongTrans F G}
    (h : α = β) (a : B) : α.app a = β.app a := by
  subst h
  rfl

/-- Underlying type of a `Cat` from a heterogeneous equality of free `Cat` objects. -/
private theorem eq_alpha_of_cat_heq {C D : Cat.{u, u}} (h : HEq C D) : C.α = D.α := by
  cases h
  rfl

/-- Category instance of a `Cat` from a heterogeneous equality of free `Cat` objects. -/
private theorem heq_str_of_cat_heq {C D : Cat.{u, u}} (h : HEq C D) :
    HEq C.str D.str := by
  cases h
  rfl

/-- Image of a morphism under heterogeneously equal functors, eliminating only free variables. -/
private theorem heq_functor_map.{w, v}
    {C₁ C₂ D₁ D₂ : Type w}
    {eC₁ : Category.{v, w} C₁} {eC₂ : Category.{v, w} C₂}
    {eD₁ : Category.{v, w} D₁} {eD₂ : Category.{v, w} D₂}
    {F : @Functor C₁ eC₁ D₁ eD₁} {G : @Functor C₂ eC₂ D₂ eD₂}
    (hC : C₁ = C₂) (hD : D₁ = D₂)
    (heC : HEq eC₁ eC₂) (heD : HEq eD₁ eD₂) (hF : HEq F G)
    {X₁ : C₁} {Y₁ : C₁} {X₂ : C₂} {Y₂ : C₂}
    (hX : HEq X₁ X₂) (hY : HEq Y₁ Y₂)
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (hf : HEq f g) :
    HEq (F.map f) (G.map g) := by
  subst hC
  subst hD
  cases heC
  cases heD
  cases hF
  cases hX
  cases hY
  cases hf
  rfl

/-- Two-fold composition from heterogeneous equality of the factors.
Elimination is only on the free endpoint and factor hypotheses. -/
private theorem heq_comp2.{w, v}
    {C₁ C₂ : Type w} {eC₁ : Category.{v, w} C₁} {eC₂ : Category.{v, w} C₂}
    (hC : C₁ = C₂) (heC : HEq eC₁ eC₂)
    {A B D : C₁} {A' B' D' : C₂}
    (hA : HEq A A') (hB : HEq B B') (hD : HEq D D')
    {f : A ⟶ B} {g : B ⟶ D}
    {f' : A' ⟶ B'} {g' : B' ⟶ D'}
    (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hC
  cases heC
  cases hA
  cases hB
  cases hD
  cases hf
  cases hg
  rfl

/-- Three-fold composition from heterogeneous equality of the factors. -/
private theorem heq_comp3.{w, v}
    {C₁ C₂ : Type w} {eC₁ : Category.{v, w} C₁} {eC₂ : Category.{v, w} C₂}
    (hC : C₁ = C₂) (heC : HEq eC₁ eC₂)
    {A B D E : C₁} {A' B' D' E' : C₂}
    (hA : HEq A A') (hB : HEq B B') (hD : HEq D D') (hE : HEq E E')
    {f : A ⟶ B} {g : B ⟶ D} {k : D ⟶ E}
    {f' : A' ⟶ B'} {g' : B' ⟶ D'} {k' : D' ⟶ E'}
    (hf : HEq f f') (hg : HEq g g') (hk : HEq k k') :
    HEq (f ≫ g ≫ k) (f' ≫ g' ≫ k') := by
  subst hC
  cases heC
  cases hA
  cases hB
  cases hD
  cases hE
  cases hf
  cases hg
  cases hk
  rfl

/-- Opposite of a scheme `eqToHom`, as a 1-cell of the locally discrete bicategory. -/
private theorem op_eqToHom_toLoc {S T : Scheme.{u}} (e : S = T) :
    (eqToHom e).op.toLoc =
      eqToHom (congrArg (fun S : Scheme.{u} =>
        (⟨op S⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)) e.symm) := by
  rw [eqToHom_op, LocallyDiscrete.eqToHom_toLoc]

/-- `map` of an `eqToHom` 1-cell is the forward functor of `eqToIso` on fibre categories. -/
private noncomputable def map_eqToHom_iso
    (F : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u, u + 1})
    {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} (p : a = b) :
    F.map (eqToHom p) ≅ (eqToIso (congrArg F.obj p)).hom := by
  cases p
  rw [eqToHom_refl, eqToIso_refl]
  exact F.mapId a

/-- CoGrothendieck `id_comp` on fibres: an identity first factor contributes `mapId.inv`
and the unitor, and the composite fibre is the second fibre up to `eqToHom`. -/
private theorem id_comp_fiber_eq
    (F : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u, u + 1})
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A : F.obj (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    {B : F.obj (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    (gFiber : A ⟶ (F.map f.op.toLoc).toFunctor.obj B) :
    (𝟙 (⟨X, A⟩ : Pseudofunctor.CoGrothendieck F) ≫
        show (⟨X, A⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨Y, B⟩ from ⟨f, gFiber⟩).fiber =
      (show (⟨X, A⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨Y, B⟩ from ⟨f, gFiber⟩).fiber ≫
        eqToHom ((Category.id_comp
          (show (⟨X, A⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨Y, B⟩ from ⟨f, gFiber⟩)) ▸
            rfl) :=
  Pseudofunctor.CoGrothendieck.Hom.congr (Category.id_comp
    (show (⟨X, A⟩ : Pseudofunctor.CoGrothendieck F) ⟶ ⟨Y, B⟩ from ⟨f, gFiber⟩))

set_option backward.isDefEq.respectTransparency false in
/-- The identity-base tail of a CoGrothendieck fibre is `mapId.hom` followed by the
second fibre, up to the `eqToHom` of `𝟙 ≫ f = f`. -/
private theorem id_map_tail
    (F : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u, u + 1})
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (A : F.obj (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ))
    (B : F.obj (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ))
    (gFiber : A ⟶ (F.map f.op.toLoc).toFunctor.obj B) :
    (F.map (𝟙 X).op.toLoc).toFunctor.map gFiber ≫
      (F.mapComp f.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app B =
    (F.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A ≫
      gFiber ≫ eqToHom (congrArg (fun k : X ⟶ Y =>
        (F.map k.op.toLoc).toFunctor.obj B) (Category.id_comp f).symm) := by
  have h := id_comp_fiber_eq F f (gFiber := gFiber)
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
    Pseudofunctor.CoGrothendieck.categoryStruct_id_base] at h
  have hunit :
      (F.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A ≫
        (F.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).inv.toNatTrans.app A =
      𝟙 ((F.map (𝟙 X).op.toLoc).toFunctor.obj A) := by
    simpa using congrArg (fun η : _ ⟶ _ => η.toNatTrans.app A)
      (F.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom_inv_id
  calc
    (F.map (𝟙 X).op.toLoc).toFunctor.map gFiber ≫
        (F.mapComp f.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app B
      = 𝟙 _ ≫ (F.map (𝟙 X).op.toLoc).toFunctor.map gFiber ≫
          (F.mapComp f.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app B := by
        simp
    _ = ((F.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A ≫
          (F.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).inv.toNatTrans.app A) ≫
          (F.map (𝟙 X).op.toLoc).toFunctor.map gFiber ≫
          (F.mapComp f.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app B := by
        rw [← hunit]
    _ = (F.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A ≫
          ((F.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).inv.toNatTrans.app A ≫
            (F.map (𝟙 X).op.toLoc).toFunctor.map gFiber ≫
            (F.mapComp f.op.toLoc (𝟙 X).op.toLoc).inv.toNatTrans.app B) := by
        simp [Category.assoc]
    _ = (F.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A ≫
          gFiber ≫ eqToHom (congrArg (fun k : X ⟶ Y =>
            (F.map k.op.toLoc).toFunctor.obj B) (Category.id_comp f).symm) := by
        rw [h]

/-- `id_map_tail` when the identity base is `eqToHom` of a scheme identification.
Elimination is only on that free equality. -/
private theorem eqToHom_map_tail
    (F : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u, u + 1})
    {X X' Y : Scheme.{u}} (e : X' = X) (f : X ⟶ Y)
    (A : F.obj (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ))
    (B : F.obj (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ))
    (gFiber : A ⟶ (F.map f.op.toLoc).toFunctor.obj B) :
    HEq
      ((F.map (eqToHom e).op.toLoc).toFunctor.map gFiber ≫
        (F.mapComp f.op.toLoc (eqToHom e).op.toLoc).inv.toNatTrans.app B)
      ((F.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A ≫
        gFiber ≫ eqToHom (congrArg (fun k : X ⟶ Y =>
          (F.map k.op.toLoc).toFunctor.obj B) (Category.id_comp f).symm)) := by
  cases e
  exact heq_of_eq (id_map_tail F f A B gFiber)

set_option backward.isDefEq.respectTransparency false in
/-- Whisker a left factor onto both sides of `eqToHom_map_tail`.
The `eqToHom` tail lives over `X'` and the `mapId` tail lives over `X`.
`Eq.rec` on `e.symm` is the identity when `e` is reflexive. -/
private theorem whisker_eqToHom_map_tail
    (F : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u, u + 1})
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (A : F.obj (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ))
    (B : F.obj (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ))
    (gFiber : A ⟶ (F.map f.op.toLoc).toFunctor.obj B)
    {X' : Scheme.{u}} (e : X' = X)
    {P : F.obj (⟨op X'⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    (left : P ⟶ (F.map (eqToHom e).op.toLoc).toFunctor.obj A) :
    HEq
      (left ≫
        ((F.map (eqToHom e).op.toLoc).toFunctor.map gFiber ≫
          (F.mapComp f.op.toLoc (eqToHom e).op.toLoc).inv.toNatTrans.app B))
      (e.symm.rec
        (motive := fun (X' : Scheme.{u}) (h : X = X') =>
          {P : F.obj (⟨op X'⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)} →
          (P ⟶ (F.map (eqToHom h.symm).op.toLoc).toFunctor.obj A) →
          (cast (congrArg
              (fun S : Scheme.{u} =>
                (F.obj (⟨op S⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ) : Type (u + 1)))
              h.symm)
            P ⟶
            (F.map ((𝟙 X ≫ f).op.toLoc)).toFunctor.obj B))
        (fun {P} (left :
            P ⟶ (F.map (eqToHom (rfl : X = X)).op.toLoc).toFunctor.obj A) =>
          left ≫
            ((F.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A ≫
              gFiber ≫ eqToHom (congrArg (fun k : X ⟶ Y =>
                (F.map k.op.toLoc).toFunctor.obj B) (Category.id_comp f).symm)))
        left) := by
  cases e
  apply heq_of_eq
  simp only [eqToHom_refl, id_map_tail]

/-- Chain the square fibre, the cast join, and the whiskered `mapId` tail. -/
private theorem heq_square_to_whisk.{w}
    {α β δ ζ : Sort w}
    {a : α} {b c : β} {d e : δ} {z : ζ}
    (hboth : HEq a b) (hjoin : b = c) (hcast : HEq c d)
    (htail : d = e) (hwhisk : HEq e z) :
    HEq a z :=
  hboth.trans ((heq_of_eq hjoin).trans (hcast.trans ((heq_of_eq htail).trans hwhisk)))

/-- Casting a composite along object equalities is the composite of the casts. -/
private theorem hom_cast_comp.{w, v}
    {C : Type w} [Category.{v, w} C]
    {A B D A' B' D' : C}
    (eA : A = A') (eB : B = B') (eD : D = D')
    (f : A ⟶ B) (g : B ⟶ D) :
    Quiver.Hom.cast eA eD (f ≫ g) =
      Quiver.Hom.cast eA eB f ≫ Quiver.Hom.cast eB eD g := by
  subst eA
  subst eB
  subst eD
  rfl

/-- Replace a cast composite by the cast of its factors, on abstract arrows. -/
private theorem cast_of_join.{w, v}
    {C : Type w} [Category.{v, w} C]
    {A B D A' B' D' : C}
    (eA : A = A') (eMid : B = B') (eD : D = D')
    {comp : A ⟶ D} {f : A ⟶ B} {g : B ⟶ D}
    (hjoin : comp = f ≫ g)
    (hcast :
      Quiver.Hom.cast eA eD (f ≫ g) =
        Quiver.Hom.cast eA eMid f ≫ Quiver.Hom.cast eMid eD g) :
    Quiver.Hom.cast eA eD comp =
      Quiver.Hom.cast eA eMid f ≫ Quiver.Hom.cast eMid eD g :=
  (congrArg (Quiver.Hom.cast eA eD) hjoin).trans hcast

/-- Replace the second factor of a cast composite. -/
private theorem cast_replace_right.{w, v}
    {C : Type w} [Category.{v, w} C]
    {A B D A' B' D' : C}
    (eA : A = A') (eMid : B = B') (eD : D = D')
    {comp : A ⟶ D} {f : A ⟶ B} {tail repl : B' ⟶ D'}
    (hjoin : Quiver.Hom.cast eA eD comp = Quiver.Hom.cast eA eMid f ≫ tail)
    (hrep : tail = repl) :
    Quiver.Hom.cast eA eD comp = Quiver.Hom.cast eA eMid f ≫ repl :=
  hjoin.trans (congrArg (fun t => Quiver.Hom.cast eA eMid f ≫ t) hrep)

/-- Two `eqToHom`s into the same object are heterogeneously equal to one identity. -/
private theorem eqToHom_heq_eqToHom_of_cod.{w, v}
    {C : Type w} [Category.{v, w} C] {X X' Y : C}
    (e : X = Y) (e' : X' = Y) :
    HEq (eqToHom e) (eqToHom e') :=
  (eqToHom_heq_id_cod X Y e).trans (eqToHom_heq_id_cod X' Y e').symm

/-- Three maps in the same hom-type whose endpoints are identified by casts: the cast of
the composite equals the composite of the casts when the first and last factors are
identified with their counterparts and the middle factor is pasted from the two
cast identifications. -/
private theorem hom_cast_comp3.{w, v}
    {C : Type w} [Category.{v, w} C]
    {A B D E A' B' D' E' : C}
    (eA : A = A') (eB : B = B') (eD : D = D') (eE : E = E')
    (f : A ⟶ B) (g : B ⟶ D) (k : D ⟶ E)
    {f' : A' ⟶ B'} {k' : D' ⟶ E'}
    (hf : Quiver.Hom.cast eA eB f = f')
    (hk : Quiver.Hom.cast eD eE k = k') :
    Quiver.Hom.cast eA eE (f ≫ g ≫ k) =
      f' ≫ (Quiver.Hom.cast eB eD g ≫ k') := by
  cases eA
  cases eB
  cases eD
  cases eE
  simp only [Quiver.Hom.cast_rfl_rfl] at hf hk
  subst hf
  subst hk
  simp only [Quiver.Hom.cast_rfl_rfl, Category.assoc]

/-- Forward iso map from heterogeneous equality of the inverse maps (free variables only). -/
private theorem heq_iso_hom_of_heq_inv.{w, v}
    {C₁ C₂ : Type w} {eC₁ : Category.{v, w} C₁} {eC₂ : Category.{v, w} C₂}
    (hC : C₁ = C₂) (heC : HEq eC₁ eC₂)
    {A B : C₁} {A' B' : C₂}
    (hA : HEq A A') (hB : HEq B B')
    {hom : A ⟶ B} {inv : B ⟶ A} {hom' : A' ⟶ B'} {inv' : B' ⟶ A'}
    (hhom : hom ≫ inv = 𝟙 A) (_hinv : inv ≫ hom = 𝟙 B)
    (hhom' : hom' ≫ inv' = 𝟙 A') (hinv' : inv' ≫ hom' = 𝟙 B')
    (h : HEq inv inv') : HEq hom hom' := by
  subst hC
  cases heC
  cases hA
  cases hB
  cases h
  apply heq_of_eq
  calc
    hom = hom ≫ 𝟙 B := (Category.comp_id hom).symm
    _ = hom ≫ (inv ≫ hom') := by rw [← hinv']
    _ = (hom ≫ inv) ≫ hom' := (Category.assoc hom inv hom').symm
    _ = 𝟙 A ≫ hom' := by rw [hhom]
    _ = hom' := Category.id_comp hom'

/-- In a pseudofunctor on `LocallyDiscrete Schemeᵒᵖ`, composing a left leg with an arrow
heterogeneously equal to `w ≫ mapId.inv` and then `mapComp (𝟙) f .inv` cancels `mapId`
against the left unitor. -/
private theorem heq_cancel_left_step
    (P : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u, u + 1})
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {X' Y' Y'' : Scheme.{u}} (eX : X' = X) (eY : Y' = Y) (eY' : Y'' = Y)
    {f' : X' ⟶ Y'} (hf : HEq f' f)
    {A_t' : P.obj (⟨op X'⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    {B_t' : P.obj (⟨op Y'⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    {B_s' : P.obj (⟨op Y''⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    {A_t : P.obj (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    {B_t : P.obj (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    {B_s : P.obj (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    (hAt : HEq A_t' A_t) (hBt : HEq B_t' B_t) (hBs : HEq B_s' B_s)
    {y' : A_t' ⟶ (P.map f'.op.toLoc).toFunctor.obj B_t'}
    {y : A_t ⟶ (P.map f.op.toLoc).toFunctor.obj B_t}
    (hy : HEq y' y)
    {b_id' : Y' ⟶ Y''} (hb_id : HEq b_id' (𝟙 Y))
    {isoB' : B_t' ⟶ (P.map b_id'.op.toLoc).toFunctor.obj B_s'}
    {w : B_t ⟶ B_s}
    (hiso : HEq isoB' (w ≫ (P.mapId (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).inv.toNatTrans.app B_s)) :
    HEq
      (y' ≫
        (P.map f'.op.toLoc).toFunctor.map isoB' ≫
        (Cat.Hom.toNatIso (P.mapComp b_id'.op.toLoc f'.op.toLoc)).inv.app B_s')
      (y ≫
        (P.map f.op.toLoc).toFunctor.map w ≫
        (P.map₂ (Bicategory.leftUnitor f.op.toLoc).inv).toNatTrans.app B_s) := by
  subst eX
  subst eY
  subst eY'
  cases hf
  cases hb_id
  cases hAt
  cases hBt
  cases hBs
  cases hy
  cases hiso
  have h_op : (𝟙 Y'').op.toLoc = 𝟙 (⟨op Y''⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ) := by
    rw [op_id, Quiver.Hom.id_toLoc]
  have h_mid :
      (P.mapId (⟨op Y''⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).inv.toNatTrans.app B_s' ≫
        (P.mapId (⟨op Y''⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app B_s' = 𝟙 _ := by
    simp
  have h_gen : ∀ (k : (⟨op Y''⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ) ⟶ ⟨op Y''⟩)
      (hk : k = 𝟙 _)
      (m : B_t' ⟶ (P.map k).toFunctor.obj B_s'),
      HEq m (w ≫ (P.mapId ⟨op Y''⟩).inv.toNatTrans.app B_s') →
      HEq ((P.map f'.op.toLoc).toFunctor.map m ≫ (P.mapComp k f'.op.toLoc).inv.toNatTrans.app B_s')
          ((P.map f'.op.toLoc).toFunctor.map w ≫ (P.map₂ (Bicategory.leftUnitor f'.op.toLoc).inv).toNatTrans.app B_s') := by
    intro k hk m hm
    subst hk
    cases hm
    apply heq_of_eq
    rw [P.mapComp_id_left_inv_app f'.op.toLoc B_s', ← Category.assoc, ← Functor.map_comp,
      Category.assoc, h_mid]
    congr 2
    exact Category.comp_id w
  have h_eq := h_gen (𝟙 Y'').op.toLoc h_op
    (w ≫ (P.mapId ⟨op Y''⟩).inv.toNatTrans.app B_s') HEq.rfl
  exact heq_of_eq (congrArg (y' ≫ ·) (eq_of_heq h_eq))

/-- Congruence of composition on the right leg of a 2-fibre-product square. -/
private theorem heq_rhs_step
    (P : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u, u + 1})
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {X' Y' : Scheme.{u}} (eX : X' = X) (eY : Y' = Y)
    {f' : X' ⟶ Y'} (hf : HEq f' f)
    {A_t' A_s' : P.obj (⟨op X'⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    {B_s' : P.obj (⟨op Y'⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    {A_t A_s : P.obj (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    {B_s : P.obj (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    (hAt : HEq A_t' A_t) (hAs : HEq A_s' A_s) (hBs : HEq B_s' B_s)
    {v' : A_t' ⟶ A_s'} {v : A_t ⟶ A_s} (hv : HEq v' v)
    {g' : A_s' ⟶ (P.map f'.op.toLoc).toFunctor.obj B_s'}
    {g : A_s ⟶ (P.map f.op.toLoc).toFunctor.obj B_s}
    (hg : HEq g' g) :
    HEq (v' ≫ g') (v ≫ g) := by
  subst eX; subst eY; cases hf; cases hAt; cases hAs; cases hBs; cases hv; cases hg; rfl

/-- If a morphism between objects equal to `Z` is heterogeneously equal to `𝟙 Z`, its
underlying scheme morphism is heterogeneously equal to `𝟙 S` for any `S = Y.left.obj`. -/
private theorem heq_id_base_left
    {C : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hSC : C.Contains (⊤_ Scheme.{u})}
    {X Y Z : Stacks.AlgebraicGeometry.BigFppfOver C (⊤_ Scheme.{u}) hSC}
    (e1 : X = Z) (e2 : Y = Z) {φ : X ⟶ Y} {S : Scheme.{u}} (hYS : Y.left.obj = S)
    (h : HEq φ (𝟙 Z)) : HEq φ.left.hom (𝟙 S) := by
  subst e1; subst e2; subst hYS; cases h; rfl

/-- Underlying base morphism from a heterogeneous equality of `ToBigFppfObj` morphisms. -/
private theorem heq_bf_base
    {C : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hSC : C.Contains (⊤_ Scheme.{u})}
    {𝒳 : StackOver (⊤_ Scheme.{u})}
    {a b a' b' : StacksBridge.ToBigFppfObj C (⊤_ Scheme.{u}) hSC 𝒳}
    (ea : a = a') (eb : b = b') {m : a ⟶ b} {m' : a' ⟶ b'}
    (h : HEq m m') : HEq m.base m'.base := by
  subst ea; subst eb; cases h; rfl

/-- Transport a morphism across an equality of base schemes and heterogeneous equalities
of its endpoints, returning a heterogeneously equal morphism in the target fibre. -/
private theorem heq_cast_hom
    {P : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u, u + 1}}
    {X₁ X₂ : Scheme.{u}} (eX : X₁ = X₂)
    {A₁ B₁ : P.obj (⟨op X₁⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    {A₂ B₂ : P.obj (⟨op X₂⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    (hA : HEq A₁ A₂) (hB : HEq B₁ B₂)
    (v₁ : A₁ ⟶ B₁) :
    ∃ v₂ : A₂ ⟶ B₂, HEq v₁ v₂ := by
  subst eX; cases hA; cases hB; exact ⟨v₁, HEq.rfl⟩

/-- Unfolding formula for the inverse of `twoFiberProduct.mapIso`. -/
private theorem twoFiberProduct_mapIso_inv_eq
    {S : Type*} [Category S]
    {F G H : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat}
    (α : F.StrongTrans H) (β : G.StrongTrans H)
    {x y : S} (u : x ⟶ y)
    (X : CategoricalPullback (α.app ⟨op y⟩).toFunctor (β.app ⟨op y⟩).toFunctor) :
    ((TauCeti.Stack.twoFiberProduct.map.{_, _} α β u.op).obj X).iso.inv =
      (β.naturality u.op.toLoc).hom.toNatTrans.app X.snd ≫
        (H.map u.op.toLoc).toFunctor.map X.iso.inv ≫
        ((Cat.Hom.toNatIso (α.naturality u.op.toLoc)).app X.fst).inv := by
  change (TauCeti.Stack.twoFiberProduct.mapIso α β u.op X).inv = _
  simp only [TauCeti.Stack.twoFiberProduct.mapIso, Iso.trans_inv, Category.assoc,
    Iso.symm_inv, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]

/-- Cancel a left-unitor 2-cell and multiply on the right by `g_iso.inv`. -/
private theorem heq_solve_inv
    (P : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u, u + 1})
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A_s A_t : P.obj (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    {B_s B_t : P.obj (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
    (y_nat : A_t ⟶ (P.map f.op.toLoc).toFunctor.obj B_t)
    (w : B_t ⟶ B_s)
    (g_iso : A_s ≅ (P.map f.op.toLoc).toFunctor.obj B_s)
    (v : A_t ⟶ A_s)
    (hsq :
      HEq
        (y_nat ≫
          (P.map f.op.toLoc).toFunctor.map w ≫
          (P.map₂ (Bicategory.leftUnitor f.op.toLoc).inv).toNatTrans.app B_s)
        (v ≫ g_iso.hom)) :
    HEq (y_nat ≫ (P.map f.op.toLoc).toFunctor.map w ≫ g_iso.inv) v := by
  have h_eq_cell :
      (P.map₂ (Bicategory.leftUnitor f.op.toLoc).inv).toNatTrans.app B_s =
      eqToHom (congrArg (fun k => (P.map k).toFunctor.obj B_s)
        (Category.id_comp f.op.toLoc).symm) := by
    have hmap₂ : ∀ {a b : LocallyDiscrete (Scheme.{u})ᵒᵖ} {k₁ k₂ : a ⟶ b} (h : k₁ = k₂)
        (Q : P.obj a),
        (P.map₂ (eqToHom h)).toNatTrans.app Q =
        eqToHom (congrArg (fun k => (P.map k).toFunctor.obj Q) h) := by
      intro a b k₁ k₂ h Q; subst h; simp
    rw [show (Bicategory.leftUnitor f.op.toLoc).inv =
      eqToHom (Category.id_comp f.op.toLoc).symm from Subsingleton.elim _ _]
    exact hmap₂ (Category.id_comp f.op.toLoc).symm B_s
  have h_strip :
      y_nat ≫ (P.map f.op.toLoc).toFunctor.map w = v ≫ g_iso.hom := by
    apply eq_of_heq
    have h_r :
        ∀ {Q : P.obj (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
          (e : (P.map f.op.toLoc).toFunctor.obj B_s = Q),
          HEq ((y_nat ≫ (P.map f.op.toLoc).toFunctor.map w) ≫ eqToHom e)
              (y_nat ≫ (P.map f.op.toLoc).toFunctor.map w) := by
      intro Q e; cases e; simp
    refine (h_r (congrArg (fun k => (P.map k).toFunctor.obj B_s)
      (Category.id_comp f.op.toLoc).symm)).symm.trans ?_
    rw [Category.assoc, ← h_eq_cell]
    exact hsq
  apply heq_of_eq
  rw [← Category.assoc, h_strip, Category.assoc, g_iso.hom_inv_id, Category.comp_id]

/-- Extract the underlying scheme morphism equality from `hGcomp : Gfun ⋙ Sread = ...`. -/
private theorem heq_G_base_left
    {C : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hSC : C.Contains (⊤_ Scheme.{u})}
    {Ua : Scheme.{u}} {𝒳 : StackOver (⊤_ Scheme.{u})}
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (Sread : (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.obj ⥤
      StacksBridge.ToBigFppfObj C (⊤_ Scheme.{u}) hSC 𝒳)
    (Sscheme : (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.obj ⥤
      StacksBridge.ToBigFppfObj C (⊤_ Scheme.{u}) hSC
        (schemeOverStack (Over.mk (Limits.terminal.from Ua))))
    (Gfun : (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.obj ⥤
      (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.obj)
    (hGcomp : Gfun ⋙ Sread =
      Sscheme ⋙ StacksBridge.toBigFppfFunctor C (⊤_ Scheme.{u}) hSC pOver)
    {a b : (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.obj}
    (φ : a ⟶ b)
    {Va Vb : Scheme.{u}} {f : Va ⟶ Vb}
    (hS : HEq (Sscheme.map φ).base.left.hom f) :
    HEq (Sread.map (Gfun.map φ)).base.left.hom f := by
  have heq_c_bf : ∀ {X Y X' Y' : StacksBridge.ToBigFppfObj C (⊤_ Scheme.{u}) hSC 𝒳}
      (e : X = X') (e' : Y' = Y) (ψ : X' ⟶ Y'), HEq (eqToHom e ≫ ψ ≫ eqToHom e') ψ := by
    intro X Y X' Y' e e' ψ; cases e; cases e'; simp
  have heq_c_over : ∀ {X Y X' Y' : Stacks.AlgebraicGeometry.BigFppfOver C (⊤_ Scheme.{u}) hSC}
      (e : X = X') (e' : Y' = Y) (ψ : X' ⟶ Y'), HEq (eqToHom e ≫ ψ ≫ eqToHom e') ψ := by
    intro X Y X' Y' e e' ψ; cases e; cases e'; simp
  have hcongr := Functor.congr_hom hGcomp φ
  have h1 : HEq (Sread.map (Gfun.map φ)).base
      ((StacksBridge.toBigFppfFunctor C (⊤_ Scheme.{u}) hSC pOver).map (Sscheme.map φ)).base :=
    heq_bf_base (Functor.congr_obj hGcomp a) (Functor.congr_obj hGcomp b)
      ((heq_of_eq hcongr).trans (heq_c_bf _ _ _))
  have h2 : HEq (Sread.map (Gfun.map φ)).base (Sscheme.map φ).base :=
    (h1.trans (heq_of_eq (StacksBridge.toBigFppfFunctor_map_base C (⊤_ Scheme.{u}) hSC pOver (Sscheme.map φ)))).trans
      (heq_c_over _ _ _)
  have h_l : ∀ {X X' Y Y' : Stacks.AlgebraicGeometry.BigFppfOver C (⊤_ Scheme.{u}) hSC}
      (eX : X = X') (eY : Y = Y') {m : X ⟶ Y} {m' : X' ⟶ Y'},
      HEq m m' → HEq m.left.hom m'.left.hom := by
    intro X X' Y Y' eX eY m m' h; cases eX; cases eY; cases h; rfl
  have hVa' : (Sread.obj (Gfun.obj a)).base = (Sscheme.obj a).base :=
    (congrArg (fun o => o.base) (Functor.congr_obj hGcomp a)).trans
      (StacksBridge.toBigFppfFunctor_obj_base C (⊤_ Scheme.{u}) hSC pOver (Sscheme.obj a))
  have hVb' : (Sread.obj (Gfun.obj b)).base = (Sscheme.obj b).base :=
    (congrArg (fun o => o.base) (Functor.congr_obj hGcomp b)).trans
      (StacksBridge.toBigFppfFunctor_obj_base C (⊤_ Scheme.{u}) hSC pOver (Sscheme.obj b))
  exact (h_l hVa' hVb' h2).trans hS

/-- The private transport lemma: first and second components of the pulled-back object
coincide, and the comparison isomorphisms are heterogeneously equal. -/
private theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePinTransportFstSnd
    (W0 : StackInGroupoids.{u}) (Ua : Scheme.{u})
    (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (h𝒳 : 𝒳.X = W0)
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hlink : HEq pOver.left p)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
    (T : Scheme.{u}) (hT : B.Contains T)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (t𝒳 : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ht𝒳eq : HEq t𝒳 t)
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
    (G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT G)
    (hequiv : Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
          (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p
        y
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
      (Stacks.CategoryTheory.presheafOfCategories (G ⋙ typeToCat)).p))
    (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj T) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hiso : Nonempty ((StacksBridge.spaceRestriction B T hT F q).toFunctor ≅ G))
    (hlarge : ∀ (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
      (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
      (hT' : B'.Contains T)
      (y' : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
      (hy' : y' ⋙ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p =
        Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
      (hylink' : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
          (y'.obj W) =
        (StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W),
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
          y'
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
        (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).p))
    (y0 : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
    (hy0 : y0 ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
    (hylink0 : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).obj
        (y0.obj W) =
      (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
    (hy0eq : y0 ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳 =
      StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳)
    (E0 : Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
          (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p
        y0
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
      (Stacks.CategoryTheory.presheafOfCategories
        ((StacksBridge.spaceRestriction B T hT F q).toFunctor ⋙ typeToCat)).p)
    (z : CategoricalPullback (p.app ⟨op π.U⟩).toFunctor (t.app ⟨op π.U⟩).toFunctor)
    (hzsnd : z.snd =
      (show ULift.{u + 1} (Discrete (π.U ⟶ T))
        from ⟨⟨q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U))⟩⟩))
    (hzform :
      HEq z.fst
        ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
          (E0.inv.functor.obj
            ⟨Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U))),
              Discrete.mk ⟨π.a.app (op π.U) (𝟙 π.U),
                  (StacksBridge.mem_spaceRestriction_iff B T hT F q
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U)))))
                    (π.a.app (op π.U) (𝟙 π.U))).2 rfl⟩⟩).y).fiber ∧
      HEq
        ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).map
          (E0.inv.functor.obj
            ⟨Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U))),
              Discrete.mk ⟨π.a.app (op π.U) (𝟙 π.U),
                  (StacksBridge.mem_spaceRestriction_iff B T hT F q
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U)))))
                    (π.a.app (op π.U) (𝟙 π.U))).2 rfl⟩⟩).iso.hom).fiber
        (z.iso.inv ≫
          (Cat.Hom.toNatIso
            (W0.toSchPseudofunctor.mapId (.mk (op π.U)))).inv.app
            ((p.app ⟨op π.U⟩).toFunctor.obj z.fst)))
    (b : Scheme.{u}ᵒᵖ)
    (e : (Pseudofunctor.ofPresheaf F).obj ⟨b⟩ ⥤
      CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
    (he : e.IsEquivalence)
    (hq : ∀ x : F.obj b, (e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).snd =
      (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨q.app b x⟩⟩))
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
      (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
      (hT' : B'.Contains T) (hb : B'.Contains b.unop)
      (y' : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
      (hy' : y' ⋙ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p =
        Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
      (hylink' : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
          (y'.obj W) =
        (StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
      (hy'eq : y' ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =
        StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳)
      (E' : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
          y'
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
        (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).p)
    (hformx : ∀ x : F.obj b,
        HEq (e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).fst
          ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b x),
              Discrete.mk ⟨x, (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b x))) x).2 rfl⟩⟩).y).fiber ∧
        HEq
          ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b x),
              Discrete.mk ⟨x, (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b x))) x).2 rfl⟩⟩).iso.hom).fiber
          ((e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).iso.inv ≫
            (Cat.Hom.toNatIso
              (W0.toSchPseudofunctor.mapId (.mk b))).inv.app
              ((p.app ⟨b⟩).toFunctor.obj
                (e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).fst)))
    (σ : F ≅ F) (hσq : σ.hom ≫ q = q) (hσinv : σ.inv ≫ q = q)
    (halign1 : ∀ (W : Scheme.{u}) (hWB : B.Contains W) (w : F.obj (op W)),
        HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB) (q.app (op W) (σ.hom.app (op W) w)),
              Discrete.mk ⟨σ.hom.app (op W) w,
                  (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                    (op (Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB) (q.app (op W) (σ.hom.app (op W) w)))) (σ.hom.app (op W) w)).2 rfl⟩⟩).y).fiber
          ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (E0.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w),
              Discrete.mk ⟨w,
                  (StacksBridge.mem_spaceRestriction_iff B T hT F q
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩⟩).y).fiber ∧
        HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB) (q.app (op W) (σ.hom.app (op W) w)),
              Discrete.mk ⟨σ.hom.app (op W) w,
                  (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                    (op (Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB) (q.app (op W) (σ.hom.app (op W) w)))) (σ.hom.app (op W) w)).2 rfl⟩⟩).iso.hom).fiber
          ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).map
            (E0.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w),
              Discrete.mk ⟨w,
                  (StacksBridge.mem_spaceRestriction_iff B T hT F q
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩⟩).iso.hom).fiber)
    (halign2 : ∀ (C : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSC : C.Contains (⊤_ Scheme.{u}))
        (hB'C : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B' C)
        (hTC : C.Contains T)
      (yC : Over (Over.left (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC (Limits.terminal.from T))) ⥤
        (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.obj)
      (hyC : yC ⋙ (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.p =
        Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC (Limits.terminal.from T)).hom)
      (hylinkC : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC 𝒳).obj
          (yC.obj W) =
        (StacksBridge.mrPointFunctor C (⊤_ Scheme.{u}) hSC 𝒳 hTC
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
      (hyCeq : yC ⋙ StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC 𝒳 =
        StacksBridge.mrPointFunctor C (⊤_ Scheme.{u}) hSC 𝒳 hTC
          (Limits.terminal.from T) t𝒳 ht𝒳)
      (EC : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.p
          yC
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap C (⊤_ Scheme.{u}) hSC pOver)))
        (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction C T hTC F q).toFunctor ⋙ typeToCat)).p),
        ∃ τ : F ≅ F, τ.hom ≫ q = q ∧ τ.inv ≫ q = q ∧
          ∀ (W : Scheme.{u}) (hWB' : B'.Contains W) (w : F.obj (op W)),
            HEq ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (EC.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject C T hTC (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hB'C hWB') (q.app (op W) (τ.hom.app (op W) w)),
              Discrete.mk ⟨τ.hom.app (op W) w,
                  (StacksBridge.mem_spaceRestriction_iff C T hTC F q
                    (op (Stacks.AlgebraicGeometry.siteObject C T hTC (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hB'C hWB') (q.app (op W) (τ.hom.app (op W) w)))) (τ.hom.app (op W) w)).2 rfl⟩⟩).y).fiber
              ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hWB' (q.app (op W) w),
              Discrete.mk ⟨w,
                  (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                    (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hWB' (q.app (op W) w))) w).2 rfl⟩⟩).y).fiber ∧
            HEq ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC 𝒳).map
            (EC.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject C T hTC (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hB'C hWB') (q.app (op W) (τ.hom.app (op W) w)),
              Discrete.mk ⟨τ.hom.app (op W) w,
                  (StacksBridge.mem_spaceRestriction_iff C T hTC F q
                    (op (Stacks.AlgebraicGeometry.siteObject C T hTC (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hB'C hWB') (q.app (op W) (τ.hom.app (op W) w)))) (τ.hom.app (op W) w)).2 rfl⟩⟩).iso.hom).fiber
              ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hWB' (q.app (op W) w),
              Discrete.mk ⟨w,
                  (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                    (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hWB' (q.app (op W) w))) w).2 rfl⟩⟩).iso.hom).fiber) :
    ∀ (x : F.obj b) (V : Scheme.{u}) (s : V ⟶ b.unop) (l : V ⟶ π.U),
        F.map s.op x = π.a.app (op V) l →
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t s.op).obj
            (e.obj (show ULift.{u + 1} (Discrete (F.obj b))
              from ⟨⟨σ.hom.app b x⟩⟩))).fst =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t l.op).obj z).fst ∧
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t s.op).obj
            (e.obj (show ULift.{u + 1} (Discrete (F.obj b))
              from ⟨⟨σ.hom.app b x⟩⟩))).snd =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t l.op).obj z).snd ∧
          HEq
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t s.op).obj
              (e.obj (show ULift.{u + 1} (Discrete (F.obj b))
                from ⟨⟨σ.hom.app b x⟩⟩))).iso.hom
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t l.op).obj z).iso.hom := by
  subst h𝒳
  -- Each strong transformation is typed by its source and target; the target is the
  -- same (`𝒳.X = W0`), so `eq_of_heq` applies at the common target type.
  have hp : pOver.left = p := by
    apply eq_of_heq
    exact hlink
  have ht : t𝒳 = t := by
    apply eq_of_heq
    exact ht𝒳eq
  -- Copy the two strong transformations at the type of `pOver.left` (resp. `t𝒳`) and
  -- substitute those copies: this keeps the `pOver.left`/`t𝒳` occurrences in the
  -- statement (including their `.left` projections) intact and lets `p`, `t` be
  -- replaced by them.
  let pL : Pseudofunctor.StrongTrans (schemeStack Ua).toSchPseudofunctor 𝒳.X.toSchPseudofunctor :=
    pOver.left
  let tL : Pseudofunctor.StrongTrans (schemeStack T).toSchPseudofunctor 𝒳.X.toSchPseudofunctor :=
    t𝒳
  have hpL : pL = pOver.left := rfl
  have htL : tL = t𝒳 := rfl
  have hpp : pL = p := hpL.trans hp
  have htt : tL = t := htL.trans ht
  subst hpp htt
  clear hp ht hpL htL
  intro x V s l hl
  classical
  -- Common larger site C containing B' and V.
  obtain ⟨C, hB'C, hCbig⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_isContained_lt_cutoff B' (Stacks.AlgebraicGeometry.Scheme.size V)
  have hVC : C.Contains V := hCbig
  have hSC : C.Contains (⊤_ Scheme.{u}) :=
    Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hB'C hSB'
  have hTC : C.Contains T :=
    Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hB'C hT'
  have hbC : C.Contains b.unop :=
    Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hB'C hb
  have hπC : C.Contains π.U :=
    Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hB'C
      (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hπ)
  -- The canonical point over C, as a functor into the total category.
  obtain ⟨yC, hyC0, hylinkC, hyCeq⟩ :=
    StacksBridge.exists_toCatFiberedInGroupoidsFunctor_obj_eq C (⊤_ Scheme.{u}) hSC 𝒳
      (StacksBridge.mrPointFunctor C (⊤_ Scheme.{u}) hSC 𝒳 hTC (Limits.terminal.from T) t𝒳 ht𝒳)
  have hyC : yC ⋙ (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC (Limits.terminal.from T)).hom :=
    hyC0.trans (StacksBridge.mrPointFunctor_comp_proj C (⊤_ Scheme.{u}) hSC 𝒳 hTC
      (Limits.terminal.from T) t𝒳 ht𝒳)
  have hBC : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B C := by
    obtain ⟨h1, hc1⟩ := hBB'
    obtain ⟨h2, hc2⟩ := hB'C
    exact ⟨h1.trans h2, fun E hE => hc2 _ (hc1 E hE)⟩
  obtain ⟨EC⟩ := hlarge C hSC hBC hTC yC hyC hylinkC
  obtain ⟨τ, hτq, hτinv, halignτ⟩ := halign2 C hSC hB'C hTC yC hyC hylinkC hyCeq EC
  -- Points at V, b and the chart, transported by σ then τ.
  set a0 : F.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
  set wV : F.obj (op V) := τ.hom.app (op V) (σ.hom.app (op V) (F.map s.op x))
  set wb : F.obj b := τ.hom.app b (σ.hom.app b x)
  set wπ : F.obj (op π.U) := τ.hom.app (op π.U) (σ.hom.app (op π.U) a0)
  have hqτ : ∀ (W : Scheme.{u}) (y : F.obj (op W)),
      q.app (op W) (τ.hom.app (op W) y) = q.app (op W) y := by
    intro W y
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hτq (op W)) y
    simpa using h
  have hqσ : ∀ (W : Scheme.{u}) (y : F.obj (op W)),
      q.app (op W) (σ.hom.app (op W) y) = q.app (op W) y := by
    intro W y
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hσq (op W)) y
    simpa using h
  have hqτσ : ∀ (W : Scheme.{u}) (y : F.obj (op W)),
      q.app (op W) (τ.hom.app (op W) (σ.hom.app (op W) y)) = q.app (op W) y :=
    fun W y => (hqτ W _).trans (hqσ W y)
  have hnatτ : ∀ {W₁ W₂ : Scheme.{u}} (f : W₂ ⟶ W₁) (y : F.obj (op W₁)),
      F.map f.op (τ.hom.app (op W₁) y) = τ.hom.app (op W₂) (F.map f.op y) := by
    intro W₁ W₂ f y
    have h := ConcreteCategory.congr_hom (NatTrans.naturality τ.hom f.op) y
    simpa using h.symm
  have hnatσ : ∀ {W₁ W₂ : Scheme.{u}} (f : W₂ ⟶ W₁) (y : F.obj (op W₁)),
      F.map f.op (σ.hom.app (op W₁) y) = σ.hom.app (op W₂) (F.map f.op y) := by
    intro W₁ W₂ f y
    have h := ConcreteCategory.congr_hom (NatTrans.naturality σ.hom f.op) y
    simpa using h.symm
  have hqnat : ∀ {W₁ W₂ : Scheme.{u}} (f : W₂ ⟶ W₁) (y : F.obj (op W₁)),
      q.app (op W₂) (F.map f.op y) = f ≫ q.app (op W₁) y := by
    intro W₁ W₂ f y
    have h := ConcreteCategory.congr_hom (q.naturality f.op) y
    simpa using h
  have hπnat : π.a.app (op V) l = F.map l.op a0 := by
    have h := ConcreteCategory.congr_hom (π.a.naturality l.op) (𝟙 π.U)
    simpa [a0] using h
  have hF_s : F.map s.op wb = wV := by
    show F.map s.op (τ.hom.app b (σ.hom.app b x)) =
      τ.hom.app (op V) (σ.hom.app (op V) (F.map s.op x))
    rw [hnatτ s, hnatσ s]
  have hF_l : F.map l.op wπ = wV := by
    show F.map l.op (τ.hom.app (op π.U) (σ.hom.app (op π.U) a0)) =
      τ.hom.app (op V) (σ.hom.app (op V) (F.map s.op x))
    rw [hnatτ l, hnatσ l, ← hπnat, hl]
  have hsite_s : s ≫ q.app b wb = q.app (op V) wV := by
    show s ≫ q.app b (τ.hom.app b (σ.hom.app b x)) =
      q.app (op V) (τ.hom.app (op V) (σ.hom.app (op V) (F.map s.op x)))
    rw [hqτσ V, hqτσ b.unop] at *
    exact (hqnat s x).symm
  have hsite_l : l ≫ q.app (op π.U) wπ = q.app (op V) wV := by
    show l ≫ q.app (op π.U) (τ.hom.app (op π.U) (σ.hom.app (op π.U) a0)) =
      q.app (op V) (τ.hom.app (op V) (σ.hom.app (op V) (F.map s.op x)))
    rw [hqτσ V, hqτσ π.U, hl, hπnat]
    exact (hqnat l a0).symm
  obtain ⟨f_s, hf_s⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq C T hTC
    (X := Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV))
    (Y := Stacks.AlgebraicGeometry.siteObject C T hTC hbC (q.app b wb)) s hsite_s
  obtain ⟨f_l, hf_l⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq C T hTC
    (X := Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV))
    (Y := Stacks.AlgebraicGeometry.siteObject C T hTC hπC (q.app (op π.U) wπ)) l hsite_l
  -- Element objects over C.
  set elV := (⟨Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV),
    Discrete.mk ⟨wV, (StacksBridge.mem_spaceRestriction_iff C T hTC F q
      (op (Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV))) wV).2 rfl⟩⟩ :
    (Stacks.CategoryTheory.presheafOfCategories ((StacksBridge.spaceRestriction C T hTC F q).toFunctor ⋙ typeToCat)).obj)
  set elb := (⟨Stacks.AlgebraicGeometry.siteObject C T hTC hbC (q.app b wb),
    Discrete.mk ⟨wb, (StacksBridge.mem_spaceRestriction_iff C T hTC F q
      (op (Stacks.AlgebraicGeometry.siteObject C T hTC hbC (q.app b wb))) wb).2 rfl⟩⟩ :
    (Stacks.CategoryTheory.presheafOfCategories ((StacksBridge.spaceRestriction C T hTC F q).toFunctor ⋙ typeToCat)).obj)
  set elπ := (⟨Stacks.AlgebraicGeometry.siteObject C T hTC hπC (q.app (op π.U) wπ),
    Discrete.mk ⟨wπ, (StacksBridge.mem_spaceRestriction_iff C T hTC F q
      (op (Stacks.AlgebraicGeometry.siteObject C T hTC hπC (q.app (op π.U) wπ))) wπ).2 rfl⟩⟩ :
    (Stacks.CategoryTheory.presheafOfCategories ((StacksBridge.spaceRestriction C T hTC F q).toFunctor ⋙ typeToCat)).obj)
  have hsrc_s : elV = ⟨Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV),
      Discrete.mk (((StacksBridge.spaceRestriction C T hTC F q).toFunctor).map f_s.op
        ⟨wb, (StacksBridge.mem_spaceRestriction_iff C T hTC F q
          (op (Stacks.AlgebraicGeometry.siteObject C T hTC hbC (q.app b wb))) wb).2 rfl⟩)⟩ := by
    apply congrArg (fun t => (⟨Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV), Discrete.mk t⟩ :
      (Stacks.CategoryTheory.presheafOfCategories ((StacksBridge.spaceRestriction C T hTC F q).toFunctor ⋙ typeToCat)).obj))
    apply Subtype.ext
    show wV = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme C T hTC).map f_s).op wb
    rw [hf_s]
    exact hF_s.symm
  have hsrc_l : elV = ⟨Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV),
      Discrete.mk (((StacksBridge.spaceRestriction C T hTC F q).toFunctor).map f_l.op
        ⟨wπ, (StacksBridge.mem_spaceRestriction_iff C T hTC F q
          (op (Stacks.AlgebraicGeometry.siteObject C T hTC hπC (q.app (op π.U) wπ))) wπ).2 rfl⟩)⟩ := by
    apply congrArg (fun t => (⟨Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV), Discrete.mk t⟩ :
      (Stacks.CategoryTheory.presheafOfCategories ((StacksBridge.spaceRestriction C T hTC F q).toFunctor ⋙ typeToCat)).obj))
    apply Subtype.ext
    show wV = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme C T hTC).map f_l).op wπ
    rw [hf_l]
    exact hF_l.symm
  set arr_s : elV ⟶ elb := eqToHom hsrc_s ≫
    Stacks.CategoryTheory.PresheafOfCategories.homMk (P := (StacksBridge.spaceRestriction C T hTC F q).toFunctor) f_s ⟨wb, (StacksBridge.mem_spaceRestriction_iff C T hTC F q
      (op (Stacks.AlgebraicGeometry.siteObject C T hTC hbC (q.app b wb))) wb).2 rfl⟩
  set arr_l : elV ⟶ elπ := eqToHom hsrc_l ≫
    Stacks.CategoryTheory.PresheafOfCategories.homMk (P := (StacksBridge.spaceRestriction C T hTC F q).toFunctor) f_l ⟨wπ, (StacksBridge.mem_spaceRestriction_iff C T hTC F q
      (op (Stacks.AlgebraicGeometry.siteObject C T hTC hπC (q.app (op π.U) wπ))) wπ).2 rfl⟩
  set Φs := EC.inv.functor.map arr_s
  set Φl := EC.inv.functor.map arr_l
  -- Components of Φs.
  have heq_conj : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y X' Y' : C} (e : X = X')
      (e' : Y' = Y) (φ : X' ⟶ Y'), HEq (eqToHom e ≫ φ ≫ eqToHom e') φ := by
    intro C _ X Y X' Y' e e' φ
    cases e
    cases e'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact HEq.rfl
  have hbase_s : arr_s.base = f_s := by
    show (eqToHom hsrc_s ≫ Stacks.CategoryTheory.PresheafOfCategories.homMk
      (P := (StacksBridge.spaceRestriction C T hTC F q).toFunctor) f_s _).base = f_s
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    have hz : (⟨wV, (StacksBridge.mem_spaceRestriction_iff C T hTC F q
        (op (Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV))) wV).2 rfl⟩ :
        ((StacksBridge.spaceRestriction C T hTC F q).toFunctor).obj
          (op (Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV)))) =
        ((StacksBridge.spaceRestriction C T hTC F q).toFunctor).map f_s.op
          ⟨wb, (StacksBridge.mem_spaceRestriction_iff C T hTC F q
            (op (Stacks.AlgebraicGeometry.siteObject C T hTC hbC (q.app b wb))) wb).2 rfl⟩ := by
      apply Subtype.ext
      show wV = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme C T hTC).map f_s).op wb
      rw [hf_s]
      exact hF_s.symm
    have h1 := congrArg Pseudofunctor.CoGrothendieck.Hom.base
      (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.eqToHom_mk (congrArg Discrete.mk hz) hsrc_s)
    rw [h1, Category.id_comp]
    rfl
  have hΦsa : HEq Φs.a f_s := by
    have h := Functor.congr_hom EC.inv.w arr_s
    refine (heq_of_eq h).trans ((heq_conj _ _ _).trans (heq_of_eq hbase_s))
  have hbase_l : arr_l.base = f_l := by
    show (eqToHom hsrc_l ≫ Stacks.CategoryTheory.PresheafOfCategories.homMk
      (P := (StacksBridge.spaceRestriction C T hTC F q).toFunctor) f_l _).base = f_l
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    have hz : (⟨wV, (StacksBridge.mem_spaceRestriction_iff C T hTC F q
        (op (Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV))) wV).2 rfl⟩ :
        ((StacksBridge.spaceRestriction C T hTC F q).toFunctor).obj
          (op (Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV)))) =
        ((StacksBridge.spaceRestriction C T hTC F q).toFunctor).map f_l.op
          ⟨wπ, (StacksBridge.mem_spaceRestriction_iff C T hTC F q
            (op (Stacks.AlgebraicGeometry.siteObject C T hTC hπC (q.app (op π.U) wπ))) wπ).2 rfl⟩ := by
      apply Subtype.ext
      show wV = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme C T hTC).map f_l).op wπ
      rw [hf_l]
      exact hF_l.symm
    have h1 := congrArg Pseudofunctor.CoGrothendieck.Hom.base
      (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.eqToHom_mk (congrArg Discrete.mk hz) hsrc_l)
    rw [h1, Category.id_comp]
    rfl
  have hΦla : HEq Φl.a f_l := by
    have h := Functor.congr_hom EC.inv.w arr_l
    refine (heq_of_eq h).trans ((heq_conj _ _ _).trans (heq_of_eq hbase_l))
  -- HEq congruence helpers (same functor/pseudofunctor, by Eq cases).
  have heq_left_hom : ∀ {X X' Y Y' : Stacks.AlgebraicGeometry.BigFppfOver C (⊤_ Scheme.{u}) hSC} (eX : X = X')
      (eY : Y = Y') {φ : X ⟶ Y} {ψ : X' ⟶ Y'}, HEq φ ψ → HEq φ.left.hom ψ.left.hom := by
    intro X X' Y Y' eX eY φ ψ h
    cases eX
    cases eY
    cases h
    exact HEq.rfl
  have heq_down_as : ∀ {S₁ S₂ : Scheme.{u}} (e : S₁ = S₂) (Ua' : Scheme.{u})
      {a : ULift.{u + 1} (Discrete (S₁ ⟶ Ua'))} {b : ULift.{u + 1} (Discrete (S₂ ⟶ Ua'))},
      HEq a b → HEq a.down.as b.down.as := by
    intro S₁ S₂ e Ua' a b h
    cases e
    cases h
    exact HEq.rfl
  have heq_comp_scheme : ∀ {V₁ V₂ V₃ V₁' V₂' V₃' : Scheme.{u}} (e1 : V₁ = V₁')
      (e2 : V₂ = V₂') (e3 : V₃ = V₃') {φ : V₁ ⟶ V₂} {ψ : V₂ ⟶ V₃}
      {φ' : V₁' ⟶ V₂'} {ψ' : V₂' ⟶ V₃'}, HEq φ φ' → HEq ψ ψ' →
      HEq (φ ≫ ψ) (φ' ≫ ψ') := by
    intro V₁ V₂ V₃ V₁' V₂' V₃' e1 e2 e3 φ ψ φ' ψ' h1 h2
    cases e1
    cases e2
    cases e3
    cases h1
    cases h2
    exact HEq.rfl
  -- Scheme fibre bases of the EC points are the expected schemes.
  have hPVx : (EC.inv.functor.obj elV).x = Stacks.AlgebraicGeometry.siteObject C T hTC hVC (q.app (op V) wV) :=
    Functor.congr_obj EC.inv.w elV
  have hPbx : (EC.inv.functor.obj elb).x = Stacks.AlgebraicGeometry.siteObject C T hTC hbC (q.app b wb) :=
    Functor.congr_obj EC.inv.w elb
  have hPπx : (EC.inv.functor.obj elπ).x = Stacks.AlgebraicGeometry.siteObject C T hTC hπC (q.app (op π.U) wπ) :=
    Functor.congr_obj EC.inv.w elπ
  have hbaseV : ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
      (EC.inv.functor.obj elV).y).base.left.obj = V := by
    have e1 : ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        (EC.inv.functor.obj elV).y).base = (EC.inv.functor.obj elV).base :=
      (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj C (⊤_ Scheme.{u}) hSC
        (EC.inv.functor.obj elV).y).symm.trans
        (EC.inv.functor.obj elV).hy
    simp only [e1, (EC.inv.functor.obj elV).hx.symm, hPVx]; rfl
  have hbaseb : ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
      (EC.inv.functor.obj elb).y).base.left.obj = b.unop := by
    have e1 : ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        (EC.inv.functor.obj elb).y).base = (EC.inv.functor.obj elb).base :=
      (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj C (⊤_ Scheme.{u}) hSC
        (EC.inv.functor.obj elb).y).symm.trans
        (EC.inv.functor.obj elb).hy
    simp only [e1, (EC.inv.functor.obj elb).hx.symm, hPbx]; rfl
  have hbaseπ : ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
      (EC.inv.functor.obj elπ).y).base.left.obj = π.U := by
    have e1 : ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        (EC.inv.functor.obj elπ).y).base = (EC.inv.functor.obj elπ).base :=
      (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj C (⊤_ Scheme.{u}) hSC
        (EC.inv.functor.obj elπ).y).symm.trans
        (EC.inv.functor.obj elπ).hy
    simp only [e1, (EC.inv.functor.obj elπ).hx.symm, hPπx]; rfl
  have hGmV : ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
      (EC.inv.functor.obj elV).y).base = (EC.inv.functor.obj elV).base :=
    (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj C (⊤_ Scheme.{u}) hSC
      (EC.inv.functor.obj elV).y).symm.trans (EC.inv.functor.obj elV).hy
  have hGmb : ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
      (EC.inv.functor.obj elb).y).base = (EC.inv.functor.obj elb).base :=
    (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj C (⊤_ Scheme.{u}) hSC
      (EC.inv.functor.obj elb).y).symm.trans (EC.inv.functor.obj elb).hy
  have hGmπ : ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
      (EC.inv.functor.obj elπ).y).base = (EC.inv.functor.obj elπ).base :=
    (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj C (⊤_ Scheme.{u}) hSC
      (EC.inv.functor.obj elπ).y).symm.trans (EC.inv.functor.obj elπ).hy
  set θs := (StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
    (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map Φs.b
  set θl := (StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
    (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map Φl.b
  have hθs_base : HEq θs.base Φs.hbase := by
    haveI := Φs.hb
    show HEq (((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map Φs.b).base) Φs.hbase
    rw [StacksBridge.toCatFiberedInGroupoidsToObj_map_base,
      IsHomLift.fac' _ Φs.hbase Φs.b]
    exact (heq_conj _ _ _).trans (heq_conj _ _ _)
  have hθl_base : HEq θl.base Φl.hbase := by
    haveI := Φl.hb
    show HEq (((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).map Φl.b).base) Φl.hbase
    rw [StacksBridge.toCatFiberedInGroupoidsToObj_map_base,
      IsHomLift.fac' _ Φl.hbase Φl.b]
    exact (heq_conj _ _ _).trans (heq_conj _ _ _)
  have hΦs_hbase : HEq Φs.hbase
      ((Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC (Limits.terminal.from T)).hom).map Φs.a) :=
    (heq_of_eq (Stacks.CategoryTheory.TwoFibreProductOver.Hom.hbase_eq Φs)).trans (heq_conj _ _ _)
  have hΦl_hbase : HEq Φl.hbase
      ((Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC (Limits.terminal.from T)).hom).map Φl.a) :=
    (heq_of_eq (Stacks.CategoryTheory.TwoFibreProductOver.Hom.hbase_eq Φl)).trans (heq_conj _ _ _)
  have hf_s' : ((Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
      (Limits.terminal.from T)).hom).map f_s).left.hom = s := hf_s
  have hf_l' : ((Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
      (Limits.terminal.from T)).hom).map f_l).left.hom = l := hf_l
  have hθs_left : HEq θs.base.left.hom s :=
    (heq_left_hom hGmV hGmb hθs_base).trans <|
    (heq_left_hom (EC.inv.functor.obj elV).hx.symm (EC.inv.functor.obj elb).hx.symm
      hΦs_hbase).trans <|
    (heq_left_hom (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
        (Limits.terminal.from T)).hom).obj hPVx)
      (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
        (Limits.terminal.from T)).hom).obj hPbx)
      (Functor.map_heq _ hPVx hPbx hΦsa)).trans (heq_of_eq hf_s')
  have hθl_left : HEq θl.base.left.hom l :=
    (heq_left_hom hGmV hGmπ hθl_base).trans <|
    (heq_left_hom (EC.inv.functor.obj elV).hx.symm (EC.inv.functor.obj elπ).hx.symm
      hΦl_hbase).trans <|
    (heq_left_hom (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
        (Limits.terminal.from T)).hom).obj hPVx)
      (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
        (Limits.terminal.from T)).hom).obj hPπx)
      (Functor.map_heq _ hPVx hPπx hΦla)).trans (heq_of_eq hf_l')
  set Eσ := e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨σ.hom.app b x⟩⟩)
  set L := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pOver.left t𝒳 s.op).obj Eσ
  set R := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pOver.left t𝒳 l.op).obj z
  have hm2 : L.fst.down.as = s ≫ Eσ.fst.down.as := rfl
  have hm4 : R.fst.down.as = l ≫ z.fst.down.as := rfl
  set FV := ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
    (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
    (EC.inv.functor.obj elV).y).fiber
  set Fb := ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
    (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
    (EC.inv.functor.obj elb).y).fiber
  set Fπ := ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
    (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
    (EC.inv.functor.obj elπ).y).fiber
  have hd_s : FV.down.as = θs.base.left.hom ≫ Fb.down.as :=
    θs.fiber.eq
  have hd_l : FV.down.as = θl.base.left.hom ≫ Fπ.down.as :=
    θl.fiber.eq
  set el'b := (⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b (σ.hom.app b x)),
    Discrete.mk ⟨σ.hom.app b x, (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
      (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b (σ.hom.app b x)))) (σ.hom.app b x)).2 rfl⟩⟩ :
    (Stacks.CategoryTheory.presheafOfCategories ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).obj)
  set el'π := (⟨Stacks.AlgebraicGeometry.siteObject B' T hT'
      (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hπ)
      (q.app (op π.U) (σ.hom.app (op π.U) a0)),
    Discrete.mk ⟨σ.hom.app (op π.U) a0,
      (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
        (op (Stacks.AlgebraicGeometry.siteObject B' T hT'
          (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hπ)
          (q.app (op π.U) (σ.hom.app (op π.U) a0)))) (σ.hom.app (op π.U) a0)).2 rfl⟩⟩ :
    (Stacks.CategoryTheory.presheafOfCategories ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).obj)
  set el0 := (⟨Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) a0),
    Discrete.mk ⟨a0, (StacksBridge.mem_spaceRestriction_iff B T hT F q
      (op (Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) a0))) a0).2 rfl⟩⟩ :
    (Stacks.CategoryTheory.presheafOfCategories ((StacksBridge.spaceRestriction B T hT F q).toFunctor ⋙ typeToCat)).obj)
  have hbaseb' : ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
      (E'.inv.functor.obj el'b).y).base.left.obj = b.unop := by
    have e1 : ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        (E'.inv.functor.obj el'b).y).base = (E'.inv.functor.obj el'b).base :=
      (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B' (⊤_ Scheme.{u}) hSB'
        (E'.inv.functor.obj el'b).y).symm.trans (E'.inv.functor.obj el'b).hy
    have hx : (E'.inv.functor.obj el'b).x =
        Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b (σ.hom.app b x)) :=
      Functor.congr_obj E'.inv.w el'b
    simp only [e1, (E'.inv.functor.obj el'b).hx.symm, hx]; rfl
  have hbaseπ' : ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
      (E'.inv.functor.obj el'π).y).base.left.obj = π.U := by
    have e1 : ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        (E'.inv.functor.obj el'π).y).base = (E'.inv.functor.obj el'π).base :=
      (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B' (⊤_ Scheme.{u}) hSB'
        (E'.inv.functor.obj el'π).y).symm.trans (E'.inv.functor.obj el'π).hy
    have hx : (E'.inv.functor.obj el'π).x = Stacks.AlgebraicGeometry.siteObject B' T hT'
        (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hπ)
        (q.app (op π.U) (σ.hom.app (op π.U) a0)) :=
      Functor.congr_obj E'.inv.w el'π
    simp only [e1, (E'.inv.functor.obj el'π).hx.symm, hx]; rfl
  have hbase0 : ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
      (E0.inv.functor.obj el0).y).base.left.obj = π.U := by
    have e1 : ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        (E0.inv.functor.obj el0).y).base = (E0.inv.functor.obj el0).base :=
      (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B (⊤_ Scheme.{u}) hSB
        (E0.inv.functor.obj el0).y).symm.trans (E0.inv.functor.obj el0).hy
    have hx : (E0.inv.functor.obj el0).x =
        Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) a0) :=
      Functor.congr_obj E0.inv.w el0
    simp only [e1, (E0.inv.functor.obj el0).hx.symm, hx]; rfl
  have hFb_down : HEq Fb.down.as
      (((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        (E'.inv.functor.obj el'b).y).fiber).down.as :=
    heq_down_as (hbaseb.trans hbaseb'.symm) Ua (halignτ b.unop hb (σ.hom.app b x)).1
  have hE'σ_down : HEq
      (((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        (E'.inv.functor.obj el'b).y).fiber).down.as Eσ.fst.down.as :=
    heq_down_as hbaseb' Ua (hformx (σ.hom.app b x)).1.symm
  have hFπ_down : HEq Fπ.down.as
      (((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        (E'.inv.functor.obj el'π).y).fiber).down.as :=
    heq_down_as (hbaseπ.trans hbaseπ'.symm) Ua
      (halignτ π.U (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hπ)
        (σ.hom.app (op π.U) a0)).1
  have hE'π_down : HEq
      (((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        (E'.inv.functor.obj el'π).y).fiber).down.as
      (((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        (E0.inv.functor.obj el0).y).fiber).down.as :=
    heq_down_as (hbaseπ'.trans hbase0.symm) Ua (halign1 π.U hπ a0).1
  have hE0_down : HEq
      (((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
        (E0.inv.functor.obj el0).y).fiber).down.as z.fst.down.as :=
    heq_down_as hbase0 Ua hzform.1.symm
  have hcomp_s : HEq (s ≫ Eσ.fst.down.as) (θs.base.left.hom ≫ Fb.down.as) :=
    heq_comp_scheme hbaseV.symm hbaseb.symm rfl hθs_left.symm
      (hFb_down.trans hE'σ_down).symm
  have hcomp_l : HEq (l ≫ z.fst.down.as) (θl.base.left.hom ≫ Fπ.down.as) :=
    heq_comp_scheme hbaseV.symm hbaseπ.symm rfl hθl_left.symm
      (hFπ_down.trans (hE'π_down.trans hE0_down)).symm
  have hLf : HEq L.fst.down.as FV.down.as :=
    (heq_of_eq hm2).trans (hcomp_s.trans (heq_of_eq hd_s.symm))
  have hRf : HEq R.fst.down.as FV.down.as :=
    (heq_of_eq hm4).trans (hcomp_l.trans (heq_of_eq hd_l.symm))
  have hfst_down : L.fst.down.as = R.fst.down.as :=
    eq_of_heq (hLf.trans hRf.symm)
  have hfst : L.fst = R.fst := by
    apply ULift.ext
    apply Discrete.ext
    exact hfst_down
  have hsnd_down : L.snd.down.as = R.snd.down.as := by
    have e1 : L.snd.down.as = s ≫ q.app b x := by
      show s ≫ Eσ.snd.down.as = s ≫ q.app b x
      rw [congrArg (fun a => a.down.as) (hq (σ.hom.app b x)), hqσ]
    have e2 : R.snd.down.as = l ≫ q.app (op π.U) a0 := by
      show l ≫ z.snd.down.as = l ≫ q.app (op π.U) a0
      rw [congrArg (fun a => a.down.as) hzsnd]
    rw [e1, e2, ← hqnat s x, hl, hπnat, hqnat l a0]
  have hsnd : L.snd = R.snd := by
    apply ULift.ext
    apply Discrete.ext
    exact hsnd_down
  -- Structure isos: alignment .2 identifies the CFG iso fibres at b and at the chart
  -- with the W0-side iso.inv conjugated by mapId.inv. The common site arrow Φs/Φl
  -- (w-square) pulls both back to the fibre over V.
  have hIso_b : HEq
      ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC 𝒳).map
        (EC.inv.functor.obj elb).iso.hom).fiber
      (Eσ.iso.inv ≫
        (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk b))).inv.app
          ((pOver.left.app ⟨b⟩).toFunctor.obj Eσ.fst)) :=
    ((halignτ b.unop hb (σ.hom.app b x)).2).trans (hformx (σ.hom.app b x)).2
  have hIso_π : HEq
      ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC 𝒳).map
        (EC.inv.functor.obj elπ).iso.hom).fiber
      (z.iso.inv ≫
        (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op π.U)))).inv.app
          ((pOver.left.app ⟨op π.U⟩).toFunctor.obj z.fst)) :=
    ((halignτ π.U
        (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hπ)
        (σ.hom.app (op π.U) a0)).2).trans
      (((halign1 π.U hπ a0).2).trans hzform.2)
  have hw_s : yC.map Φs.a ≫ (EC.inv.functor.obj elb).iso.hom =
      (EC.inv.functor.obj elV).iso.hom ≫
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap C (⊤_ Scheme.{u}) hSC pOver)).map Φs.b :=
    Φs.w
  have hw_l : yC.map Φl.a ≫ (EC.inv.functor.obj elπ).iso.hom =
      (EC.inv.functor.obj elV).iso.hom ≫
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap C (⊤_ Scheme.{u}) hSC pOver)).map Φl.b :=
    Φl.w
  have hheq : HEq L.iso.hom R.iso.hom := by
    -- `toCatFiberedInGroupoidsToObj` is the identity, so `hIso_b` and `hIso_π`
    -- are the fibre components of the comparison isos.
    let Sread := StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC 𝒳
    let Gfun := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
      (StacksBridge.toCatFiberedInGroupoidsMap C (⊤_ Scheme.{u}) hSC pOver)
    let isoV := (EC.inv.functor.obj elV).iso
    let isoB := (EC.inv.functor.obj elb).iso
    let isoPi := (EC.inv.functor.obj elπ).iso
    have hb_fib : HEq (Sread.map isoB.hom).fiber
        (Eσ.iso.inv ≫
          (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk b))).inv.app
            ((pOver.left.app ⟨b⟩).toFunctor.obj Eσ.fst)) :=
      hIso_b
    have hπ_fib : HEq (Sread.map isoPi.hom).fiber
        (z.iso.inv ≫
          (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op π.U)))).inv.app
            ((pOver.left.app ⟨op π.U⟩).toFunctor.obj z.fst)) :=
      hIso_π
    -- `Φs.w` and `Φl.w` are the 2-fibre-product squares. Fibres are heterogeneously
    -- equal: the fibre type depends on the base of the arrow.
    have hs_sq : HEq (Sread.map (yC.map Φs.a ≫ isoB.hom)).fiber
        (Sread.map (isoV.hom ≫ Gfun.map Φs.b)).fiber :=
      hw_s ▸ HEq.rfl
    have hl_sq : HEq (Sread.map (yC.map Φl.a ≫ isoPi.hom)).fiber
        (Sread.map (isoV.hom ≫ Gfun.map Φl.b)).fiber :=
      hw_l ▸ HEq.rfl
    -- CoGrothendieck composition: a vertical iso contributes its fibre outside
    -- `map` when it is the first factor, and inside `map` of `s` or `l` when it
    -- is the second factor.
    have hs_compL : Sread.map (yC.map Φs.a ≫ isoB.hom) =
        Sread.map (yC.map Φs.a) ≫ Sread.map isoB.hom :=
      Sread.map_comp _ _
    have hs_compR : Sread.map (isoV.hom ≫ Gfun.map Φs.b) =
        Sread.map isoV.hom ≫ Sread.map (Gfun.map Φs.b) :=
      Sread.map_comp _ _
    have hl_compL : Sread.map (yC.map Φl.a ≫ isoPi.hom) =
        Sread.map (yC.map Φl.a) ≫ Sread.map isoPi.hom :=
      Sread.map_comp _ _
    have hl_compR : Sread.map (isoV.hom ≫ Gfun.map Φl.b) =
        Sread.map isoV.hom ≫ Sread.map (Gfun.map Φl.b) :=
      Sread.map_comp _ _
    have hs_left := StacksBridge.toBigFppfObj_comp_fiber C (⊤_ Scheme.{u}) hSC
      (Sread.map (yC.map Φs.a)) (Sread.map isoB.hom)
    have hs_right := StacksBridge.toBigFppfObj_comp_fiber C (⊤_ Scheme.{u}) hSC
      (Sread.map isoV.hom) (Sread.map (Gfun.map Φs.b))
    have hl_left := StacksBridge.toBigFppfObj_comp_fiber C (⊤_ Scheme.{u}) hSC
      (Sread.map (yC.map Φl.a)) (Sread.map isoPi.hom)
    have hl_right := StacksBridge.toBigFppfObj_comp_fiber C (⊤_ Scheme.{u}) hSC
      (Sread.map isoV.hom) (Sread.map (Gfun.map Φl.b))
    -- Split the square into its two legs, then expand each leg by `comp_fiber`.
    -- The fibre projection is dependent on the base, so transport by `▸`.
    have hs_pieceL : HEq (Sread.map (yC.map Φs.a ≫ isoB.hom)).fiber
        (Sread.map (yC.map Φs.a) ≫ Sread.map isoB.hom).fiber :=
      hs_compL ▸ HEq.rfl
    have hs_pieceR : HEq (Sread.map (isoV.hom ≫ Gfun.map Φs.b)).fiber
        (Sread.map isoV.hom ≫ Sread.map (Gfun.map Φs.b)).fiber :=
      hs_compR ▸ HEq.rfl
    have hl_pieceL : HEq (Sread.map (yC.map Φl.a ≫ isoPi.hom)).fiber
        (Sread.map (yC.map Φl.a) ≫ Sread.map isoPi.hom).fiber :=
      hl_compL ▸ HEq.rfl
    have hl_pieceR : HEq (Sread.map (isoV.hom ≫ Gfun.map Φl.b)).fiber
        (Sread.map isoV.hom ≫ Sread.map (Gfun.map Φl.b)).fiber :=
      hl_compR ▸ HEq.rfl
    have hs_expL := hs_pieceL.trans (heq_of_eq hs_left)
    have hs_expR := hs_pieceR.trans (heq_of_eq hs_right)
    have hl_expL := hl_pieceL.trans (heq_of_eq hl_left)
    have hl_expR := hl_pieceR.trans (heq_of_eq hl_right)
    have hs_both := (hs_expL.symm.trans hs_sq).trans hs_expR
    have hl_both := (hl_expL.symm.trans hl_sq).trans hl_expR
    -- Comparison isos are vertical over the identity of the base.
    have hVbase :=
      letI : ((StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.p).IsHomLift
          (𝟙 (EC.inv.functor.obj elV).base) isoV.hom :=
        (EC.inv.functor.obj elV).vertical
      CategoryTheory.IsHomLift.fac'
        ((StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.p)
        (𝟙 (EC.inv.functor.obj elV).base) isoV.hom
    have hBbase :=
      letI : ((StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.p).IsHomLift
          (𝟙 (EC.inv.functor.obj elb).base) isoB.hom :=
        (EC.inv.functor.obj elb).vertical
      CategoryTheory.IsHomLift.fac'
        ((StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.p)
        (𝟙 (EC.inv.functor.obj elb).base) isoB.hom
    have hπbase :=
      letI : ((StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.p).IsHomLift
          (𝟙 (EC.inv.functor.obj elπ).base) isoPi.hom :=
        (EC.inv.functor.obj elπ).vertical
      CategoryTheory.IsHomLift.fac'
        ((StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.p)
        (𝟙 (EC.inv.functor.obj elπ).base) isoPi.hom
    -- `Gfun ⋙ Sread` is `pOver` on the underlying total category, so the `b`-leg
    -- fibre is `pOver.left` applied to that leg, followed by naturality of `pOver.left`.
    let Sscheme := StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
      (schemeOverStack (Over.mk (Limits.terminal.from Ua)))
    have hGcomp :
        Gfun ⋙ Sread =
          Sscheme ⋙ StacksBridge.toBigFppfFunctor C (⊤_ Scheme.{u}) hSC pOver :=
      StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_comp_toObj
        C (⊤_ Scheme.{u}) hSC pOver
    have hGmap_s : HEq ((Gfun ⋙ Sread).map Φs.b)
        ((Sscheme ⋙ StacksBridge.toBigFppfFunctor C (⊤_ Scheme.{u}) hSC pOver).map
          Φs.b) :=
      hGcomp ▸ HEq.rfl
    have hGmap_l : HEq ((Gfun ⋙ Sread).map Φl.b)
        ((Sscheme ⋙ StacksBridge.toBigFppfFunctor C (⊤_ Scheme.{u}) hSC pOver).map
          Φl.b) :=
      hGcomp ▸ HEq.rfl
    have hGnat_s := StacksBridge.toBigFppfFunctor_map_fiber C (⊤_ Scheme.{u}) hSC pOver
      (Sscheme.map Φs.b)
    have hGnat_l := StacksBridge.toBigFppfFunctor_map_fiber C (⊤_ Scheme.{u}) hSC pOver
      (Sscheme.map Φl.b)
    -- Opaque functors: read the legs as `HEq`, then project the fibre by `▸`.
    have hGfib_s : HEq ((Gfun ⋙ Sread).map Φs.b).fiber
        ((Sscheme ⋙ StacksBridge.toBigFppfFunctor C (⊤_ Scheme.{u}) hSC pOver).map
          Φs.b).fiber :=
      hGcomp ▸ HEq.rfl
    have hGfib_l : HEq ((Gfun ⋙ Sread).map Φl.b).fiber
        ((Sscheme ⋙ StacksBridge.toBigFppfFunctor C (⊤_ Scheme.{u}) hSC pOver).map
          Φl.b).fiber :=
      hGcomp ▸ HEq.rfl
    have hyCmap_s : HEq ((yC ⋙ Sread).map Φs.a)
        ((StacksBridge.mrPointFunctor C (⊤_ Scheme.{u}) hSC 𝒳 hTC
          (Limits.terminal.from T) t𝒳 ht𝒳).map Φs.a) :=
      hyCeq ▸ HEq.rfl
    have hyCmap_l : HEq ((yC ⋙ Sread).map Φl.a)
        ((StacksBridge.mrPointFunctor C (⊤_ Scheme.{u}) hSC 𝒳 hTC
          (Limits.terminal.from T) t𝒳 ht𝒳).map Φl.a) :=
      hyCeq ▸ HEq.rfl
    have hyCfib_s : HEq ((yC ⋙ Sread).map Φs.a).fiber
        ((StacksBridge.mrPointFunctor C (⊤_ Scheme.{u}) hSC 𝒳 hTC
          (Limits.terminal.from T) t𝒳 ht𝒳).map Φs.a).fiber :=
      hyCeq ▸ HEq.rfl
    have hyCfib_l : HEq ((yC ⋙ Sread).map Φl.a).fiber
        ((StacksBridge.mrPointFunctor C (⊤_ Scheme.{u}) hSC 𝒳 hTC
          (Limits.terminal.from T) t𝒳 ht𝒳).map Φl.a).fiber :=
      hyCeq ▸ HEq.rfl
    -- Point-functor fibre is `t𝒳` on the site arrow; unfold that fibre.
    have hmr_s := StacksBridge.mrPointFunctor_map_fiber_heq C (⊤_ Scheme.{u}) hSC 𝒳 hTC
      (Limits.terminal.from T) t𝒳 ht𝒳 Φs.a
    have hmr_l := StacksBridge.mrPointFunctor_map_fiber_heq C (⊤_ Scheme.{u}) hSC 𝒳 hTC
      (Limits.terminal.from T) t𝒳 ht𝒳 Φl.a
    have hcg_s := Pseudofunctor.CoGrothendieck.map_map_fiber t𝒳
      ((StacksBridge.mrSiteToSchemeStack C hTC).map Φs.a)
    have hcg_l := Pseudofunctor.CoGrothendieck.map_map_fiber t𝒳
      ((StacksBridge.mrSiteToSchemeStack C hTC).map Φl.a)
    -- `a`-leg fibre is `t𝒳` on the site arrow, then naturality of `t𝒳`.
    have hyUnfold_s := (hyCfib_s.trans hmr_s).trans (heq_of_eq hcg_s)
    have hyUnfold_l := (hyCfib_l.trans hmr_l).trans (heq_of_eq hcg_l)
    -- `b`-leg fibre is `pOver.left` on the scheme arrow, then naturality of `pOver.left`.
    have hGunfold_s := hGfib_s.trans hGnat_s
    have hGunfold_l := hGfib_l.trans hGnat_l
    -- Vertical comparison isos have identity base, up to the `eqToHom` sandwich of `fac'`.
    have hIsoV_base : HEq (Sread.map isoV.hom).base (𝟙 (EC.inv.functor.obj elV).base) := by
      rw [StacksBridge.toCatFiberedInGroupoidsToObj_map_base, hVbase]
      exact (heq_conj _ _ _).trans (heq_conj _ _ _)
    have hIsoB_base : HEq (Sread.map isoB.hom).base (𝟙 (EC.inv.functor.obj elb).base) := by
      rw [StacksBridge.toCatFiberedInGroupoidsToObj_map_base, hBbase]
      exact (heq_conj _ _ _).trans (heq_conj _ _ _)
    have hIsoPi_base : HEq (Sread.map isoPi.hom).base (𝟙 (EC.inv.functor.obj elπ).base) := by
      rw [StacksBridge.toCatFiberedInGroupoidsToObj_map_base, hπbase]
      exact (heq_conj _ _ _).trans (heq_conj _ _ _)
    -- The identity is on `(EC.obj).base`, the stored base is on the two fibre legs.
    -- The hom-types match only after `cast`.
    -- Endpoints of the two structure isos, over the common scheme `V`.
    have hDom : HEq ((pOver.left.app ⟨op V⟩).toFunctor.obj L.fst)
        ((pOver.left.app ⟨op V⟩).toFunctor.obj R.fst) :=
      heq_of_eq (congrArg ((pOver.left.app ⟨op V⟩).toFunctor.obj) hfst)
    have hCod : HEq ((t𝒳.app ⟨op V⟩).toFunctor.obj L.snd)
        ((t𝒳.app ⟨op V⟩).toFunctor.obj R.snd) :=
      heq_of_eq (congrArg ((t𝒳.app ⟨op V⟩).toFunctor.obj) hsnd)
    -- The two legs of a vertical comparison iso lie over the same base object.
    have hVx : (Sread.obj (yC.obj (EC.inv.functor.obj elV).x)).base =
        (EC.inv.functor.obj elV).base := by
      refine ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj C (⊤_ Scheme.{u}) hSC
        (yC.obj (EC.inv.functor.obj elV).x)).symm).trans ?_
      refine (congrArg (fun F => F.obj (EC.inv.functor.obj elV).x) hyC).trans ?_
      exact (EC.inv.functor.obj elV).hx
    have hVy : (Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).base =
        (EC.inv.functor.obj elV).base := by
      have hobj := congrArg (fun F => F.obj (EC.inv.functor.obj elV).y) hGcomp
      exact (congrArg (fun a => a.base) hobj).trans
        ((StacksBridge.toBigFppfFunctor_obj_base C (⊤_ Scheme.{u}) hSC pOver
          (Sscheme.obj (EC.inv.functor.obj elV).y)).trans hGmV)
    have hBx : (Sread.obj (yC.obj (EC.inv.functor.obj elb).x)).base =
        (EC.inv.functor.obj elb).base := by
      refine ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj C (⊤_ Scheme.{u}) hSC
        (yC.obj (EC.inv.functor.obj elb).x)).symm).trans ?_
      refine (congrArg (fun F => F.obj (EC.inv.functor.obj elb).x) hyC).trans ?_
      exact (EC.inv.functor.obj elb).hx
    have hBy : (Sread.obj (Gfun.obj (EC.inv.functor.obj elb).y)).base =
        (EC.inv.functor.obj elb).base := by
      have hobj := congrArg (fun F => F.obj (EC.inv.functor.obj elb).y) hGcomp
      exact (congrArg (fun a => a.base) hobj).trans
        ((StacksBridge.toBigFppfFunctor_obj_base C (⊤_ Scheme.{u}) hSC pOver
          (Sscheme.obj (EC.inv.functor.obj elb).y)).trans hGmb)
    have hπx : (Sread.obj (yC.obj (EC.inv.functor.obj elπ).x)).base =
        (EC.inv.functor.obj elπ).base := by
      refine ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj C (⊤_ Scheme.{u}) hSC
        (yC.obj (EC.inv.functor.obj elπ).x)).symm).trans ?_
      refine (congrArg (fun F => F.obj (EC.inv.functor.obj elπ).x) hyC).trans ?_
      exact (EC.inv.functor.obj elπ).hx
    have hπy : (Sread.obj (Gfun.obj (EC.inv.functor.obj elπ).y)).base =
        (EC.inv.functor.obj elπ).base := by
      have hobj := congrArg (fun F => F.obj (EC.inv.functor.obj elπ).y) hGcomp
      exact (congrArg (fun a => a.base) hobj).trans
        ((StacksBridge.toBigFppfFunctor_obj_base C (⊤_ Scheme.{u}) hSC pOver
          (Sscheme.obj (EC.inv.functor.obj elπ).y)).trans hGmπ)
    -- Free endpoints, so `cases` can turn a vertical base into `eqToHom ≫ 𝟙 ≫` nothing:
    -- the codomain is already the identity's object.
    have heq_left_id : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver C (⊤_ Scheme.{u}) hSC}
        (e : X = Y) {φ : X ⟶ Y}, HEq φ (𝟙 Y) →
        φ.left.hom = eqToHom (congrArg (fun b => b.left.obj) e) ≫ 𝟙 Y.left.obj := by
      intro X Y e φ h
      cases e
      cases h
      simp
    have hV_id := heq_left_id (hVx.trans hVy.symm) (hVy.symm ▸ hIsoV_base)
    have hB_id := heq_left_id (hBx.trans hBy.symm) (hBy.symm ▸ hIsoB_base)
    have hπ_id := heq_left_id (hπx.trans hπy.symm) (hπy.symm ▸ hIsoPi_base)
    -- Opposite reverses the composite: identity first, then the scheme transport.
    have hV_op :
        ((eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm)) ≫
            𝟙 ((Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).base.left.obj)).op.toLoc) =
          (𝟙 ((Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).base.left.obj)).op.toLoc ≫
            (eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))).op.toLoc := by
      rw [op_comp, Quiver.Hom.comp_toLoc]
    have hV_op_id :
        (𝟙 ((Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).base.left.obj)).op.toLoc =
          𝟙 (⟨op ((Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).base.left.obj)⟩ :
            LocallyDiscrete (Scheme.{u})ᵒᵖ) := by
      rw [op_id, Quiver.Hom.id_toLoc]
    -- `𝟙 ≫ eqToHom` is the `eqToHom` itself, so the split fibre lands on that 1-cell.
    have hloc_id_V :
        (𝟙 (⟨op ((Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).base.left.obj)⟩ :
            LocallyDiscrete (Scheme.{u})ᵒᵖ) ≫
          (eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))).op.toLoc) =
        (eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))).op.toLoc :=
      Category.id_comp _
    -- The chart tail along `eqToHom` is `mapId` plus the chart fibre plus `eqToHom`.
    -- Both pins use the same vertical `eqToHom`, so the tails meet.
    have htail_s :=
      eqToHom_map_tail 𝒳.X.toSchPseudofunctor
        (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))
        (Sread.map (Gfun.map Φs.b)).base.left.hom
        (Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).fiber
        (Sread.obj (Gfun.obj (EC.inv.functor.obj elb).y)).fiber
        (Sread.map (Gfun.map Φs.b)).fiber
    have htail_l :=
      eqToHom_map_tail 𝒳.X.toSchPseudofunctor
        (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))
        (Sread.map (Gfun.map Φl.b)).base.left.hom
        (Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).fiber
        (Sread.obj (Gfun.obj (EC.inv.functor.obj elπ).y)).fiber
        (Sread.map (Gfun.map Φl.b)).fiber
    -- The vertical 1-cell is the `eqToHom` 1-cell, so the chart tail does not
    -- see which representative was used. Transport is `▸` on that equality.
    have hcell :
        (Sread.map isoV.hom).base.left.hom.op.toLoc =
          (eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))).op.toLoc := by
      calc
        (Sread.map isoV.hom).base.left.hom.op.toLoc
          = ((eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm)) ≫
              𝟙 ((Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).base.left.obj))).op.toLoc :=
            congrArg (fun φ => φ.op.toLoc) hV_id
        _ = (𝟙 ((Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).base.left.obj)).op.toLoc ≫
              (eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))).op.toLoc := hV_op
        _ = 𝟙 (⟨op ((Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).base.left.obj)⟩ :
              LocallyDiscrete (Scheme.{u})ᵒᵖ) ≫
              (eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))).op.toLoc := by
            rw [hV_op_id]
        _ = (eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))).op.toLoc := hloc_id_V
    have htail_cells_s : HEq
        ((𝒳.X.toSchPseudofunctor.map
            ((Sread.map isoV.hom).base.left.hom.op.toLoc)).toFunctor.map
          (Sread.map (Gfun.map Φs.b)).fiber ≫
          (𝒳.X.toSchPseudofunctor.mapComp
              (Sread.map (Gfun.map Φs.b)).base.left.hom.op.toLoc
              ((Sread.map isoV.hom).base.left.hom.op.toLoc)).inv.toNatTrans.app
            (Sread.obj (Gfun.obj (EC.inv.functor.obj elb).y)).fiber)
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))).op.toLoc)).toFunctor.map
          (Sread.map (Gfun.map Φs.b)).fiber ≫
          (𝒳.X.toSchPseudofunctor.mapComp
              (Sread.map (Gfun.map Φs.b)).base.left.hom.op.toLoc
              ((eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))).op.toLoc)).inv.toNatTrans.app
            (Sread.obj (Gfun.obj (EC.inv.functor.obj elb).y)).fiber) :=
      hcell ▸ HEq.rfl
    have htail_cells_l : HEq
        ((𝒳.X.toSchPseudofunctor.map
            ((Sread.map isoV.hom).base.left.hom.op.toLoc)).toFunctor.map
          (Sread.map (Gfun.map Φl.b)).fiber ≫
          (𝒳.X.toSchPseudofunctor.mapComp
              (Sread.map (Gfun.map Φl.b)).base.left.hom.op.toLoc
              ((Sread.map isoV.hom).base.left.hom.op.toLoc)).inv.toNatTrans.app
            (Sread.obj (Gfun.obj (EC.inv.functor.obj elπ).y)).fiber)
        ((𝒳.X.toSchPseudofunctor.map
            ((eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))).op.toLoc)).toFunctor.map
          (Sread.map (Gfun.map Φl.b)).fiber ≫
          (𝒳.X.toSchPseudofunctor.mapComp
              (Sread.map (Gfun.map Φl.b)).base.left.hom.op.toLoc
              ((eqToHom (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))).op.toLoc)).inv.toNatTrans.app
            (Sread.obj (Gfun.obj (EC.inv.functor.obj elπ).y)).fiber) :=
      hcell ▸ HEq.rfl
    have hs_simplified := htail_cells_s.trans htail_s
    have hl_simplified := htail_cells_l.trans htail_l
    -- Endpoints of the two chart tails agree because the 1-cells are equal.
    have hdom_eq :=
      congrArg
        (fun c =>
          (𝒳.X.toSchPseudofunctor.map c).toFunctor.obj
            (Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).fiber)
        hcell
    have hcod_s :=
      congrArg
        (fun c =>
          (𝒳.X.toSchPseudofunctor.map
              ((Sread.map (Gfun.map Φs.b)).base.left.hom.op.toLoc ≫ c)).toFunctor.obj
            (Sread.obj (Gfun.obj (EC.inv.functor.obj elb).y)).fiber)
        hcell
    have hcod_l :=
      congrArg
        (fun c =>
          (𝒳.X.toSchPseudofunctor.map
              ((Sread.map (Gfun.map Φl.b)).base.left.hom.op.toLoc ≫ c)).toFunctor.obj
            (Sread.obj (Gfun.obj (EC.inv.functor.obj elπ).y)).fiber)
        hcell
    have htail_eq_s :=
      (Quiver.Hom.cast_eq_iff_heq hdom_eq hcod_s _ _).2 htail_cells_s
    have htail_eq_l :=
      (Quiver.Hom.cast_eq_iff_heq hdom_eq hcod_l _ _).2 htail_cells_l
    -- One shared tail, so the cast-join does not compare three copies.
    let vtail_s :=
      ((𝒳.X.toSchPseudofunctor.map
          ((Sread.map isoV.hom).base.left.hom.op.toLoc)).toFunctor.map
        (Sread.map (Gfun.map Φs.b)).fiber) ≫
      (𝒳.X.toSchPseudofunctor.mapComp
          (Sread.map (Gfun.map Φs.b)).base.left.hom.op.toLoc
          ((Sread.map isoV.hom).base.left.hom.op.toLoc)).inv.toNatTrans.app
        (Sread.obj (Gfun.obj (EC.inv.functor.obj elb).y)).fiber
    let vtail_l :=
      ((𝒳.X.toSchPseudofunctor.map
          ((Sread.map isoV.hom).base.left.hom.op.toLoc)).toFunctor.map
        (Sread.map (Gfun.map Φl.b)).fiber) ≫
      (𝒳.X.toSchPseudofunctor.mapComp
          (Sread.map (Gfun.map Φl.b)).base.left.hom.op.toLoc
          ((Sread.map isoV.hom).base.left.hom.op.toLoc)).inv.toNatTrans.app
        (Sread.obj (Gfun.obj (EC.inv.functor.obj elπ).y)).fiber
    have hs_joined :
        (Sread.map isoV.hom ≫ Sread.map (Gfun.map Φs.b)).fiber =
          (Sread.map isoV.hom).fiber ≫ vtail_s :=
      hs_right
    have hl_joined :
        (Sread.map isoV.hom ≫ Sread.map (Gfun.map Φl.b)).fiber =
          (Sread.map isoV.hom).fiber ≫ vtail_l :=
      hl_right
    have hs_cast_joined :=
      hom_cast_comp (eA := rfl) (eB := hdom_eq) (eD := hcod_s)
        (Sread.map isoV.hom).fiber vtail_s
    have hl_cast_joined :=
      hom_cast_comp (eA := rfl) (eB := hdom_eq) (eD := hcod_l)
        (Sread.map isoV.hom).fiber vtail_l
    have hs_vert_join :=
      cast_of_join rfl hdom_eq hcod_s hs_joined hs_cast_joined
    have hl_vert_join :=
      cast_of_join rfl hdom_eq hcod_l hl_joined hl_cast_joined
    have hs_vert_tail :=
      cast_replace_right rfl hdom_eq hcod_s hs_vert_join htail_eq_s
    have hl_vert_tail :=
      cast_replace_right rfl hdom_eq hcod_l hl_vert_join htail_eq_l
    -- Cast the vertical fibre in front of the `mapId` chart tail.
    have hs_whisk :=
      whisker_eqToHom_map_tail 𝒳.X.toSchPseudofunctor
        (Sread.map (Gfun.map Φs.b)).base.left.hom
        (Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).fiber
        (Sread.obj (Gfun.obj (EC.inv.functor.obj elb).y)).fiber
        (Sread.map (Gfun.map Φs.b)).fiber
        (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))
        (Quiver.Hom.cast rfl hdom_eq (Sread.map isoV.hom).fiber)
    have hl_whisk :=
      whisker_eqToHom_map_tail 𝒳.X.toSchPseudofunctor
        (Sread.map (Gfun.map Φl.b)).base.left.hom
        (Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).fiber
        (Sread.obj (Gfun.obj (EC.inv.functor.obj elπ).y)).fiber
        (Sread.map (Gfun.map Φl.b)).fiber
        (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))
        (Quiver.Hom.cast rfl hdom_eq (Sread.map isoV.hom).fiber)
    -- Square fibre, cast join, then the whiskered `mapId` chart tail.
    have hs_pin :=
      heq_square_to_whisk hs_both hs_joined.symm
        ((Quiver.Hom.cast_heq rfl hcod_s
            ((Sread.map isoV.hom ≫ Sread.map (Gfun.map Φs.b)).fiber)).symm)
        hs_vert_tail hs_whisk
    have hl_pin :=
      heq_square_to_whisk hl_both hl_joined.symm
        ((Quiver.Hom.cast_heq rfl hcod_l
            ((Sread.map isoV.hom ≫ Sread.map (Gfun.map Φl.b)).fiber)).symm)
        hl_vert_tail hl_whisk
    -- Finish `hheq` via `heq_iso_hom_of_heq_inv`: show both `L.iso.inv` and `R.iso.inv`
    -- are heterogeneously equal to the same vertical iso fibre `isoV.hom.fiber ≫ mapId.hom`.
    apply heq_iso_hom_of_heq_inv rfl HEq.rfl hDom hCod
      L.iso.hom_inv_id L.iso.inv_hom_id R.iso.hom_inv_id R.iso.inv_hom_id
    -- Discrete-fibre helper: a functor applied to a morphism that equals `eqToHom` drops out of a composite.
    have h_comp_nat_of_disc :
        ∀ {E D : Type (u + 1)} [Category.{u} E] [Category.{u} D]
          (K : E ⥤ D) {x y : E} {z : D} (m : x ⟶ y) (g : K.obj y ⟶ z)
          (hxy : x = y) (hm : m = eqToHom hxy),
          HEq (K.map m ≫ g) g := by
      intro E D _ _ K x y z m g hxy hm
      subst hxy
      subst hm
      exact heq_of_eq (by simp)
    -- Helper: `eqToHom` on the right of a morphism preserves `HEq`.
    have heq_comp_eqToHom_r : ∀ {D : Type (u + 1)} [Category.{u} D] {X Y Z : D}
        (f : X ⟶ Y) (e : Y = Z), HEq (f ≫ eqToHom e) f := by
      intro D _ X Y Z f e; cases e; simp
    -- Helper: `HEq` of `ULift (Discrete (S ⟶ Z))` from `HEq` of `down.as`.
    have heq_ulift_of_down : ∀ {S₁ S₂ : Scheme.{u}} (e : S₁ = S₂) (Z : Scheme.{u})
        {a : ULift.{u + 1} (Discrete (S₁ ⟶ Z))} {b : ULift.{u + 1} (Discrete (S₂ ⟶ Z))},
        HEq a.down.as b.down.as → HEq a b := by
      intro S₁ S₂ e Z a b h
      cases e
      exact heq_of_eq (ULift.ext (Discrete.ext (eq_of_heq h)))
    -- Helper: congruence of `α.naturality f.op.toLoc .hom.app x` under `HEq` of `f` and `x`.
    have heq_st_nat_hom : ∀ {F : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u, u + 1}}
        (α : F.StrongTrans 𝒳.X.toSchPseudofunctor)
        {X₁ X₂ Y₁ Y₂ : Scheme.{u}} (eX : X₁ = X₂) (eY : Y₁ = Y₂)
        {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (hf : HEq f₁ f₂)
        {x₁ : F.obj ⟨op Y₁⟩} {x₂ : F.obj ⟨op Y₂⟩} (hx : HEq x₁ x₂),
        HEq ((α.naturality f₁.op.toLoc).hom.toNatTrans.app x₁)
            ((α.naturality f₂.op.toLoc).hom.toNatTrans.app x₂) := by
      intro F α X₁ X₂ Y₁ Y₂ eX eY f₁ f₂ hf x₁ x₂ hx
      cases eX; cases eY; cases hf; cases hx; rfl
    -- Step 1: Identify `(yC.map Φs/l.a).fiber` with `t𝒳.naturality`.
    have hV_a_obj :
        ((StacksBridge.mrSiteToSchemeStack C hTC).obj (EC.inv.functor.obj elV).x).base = V := by
      rw [(StacksBridge.mrSiteToSchemeStack_map C hTC Φs.a).1, hPVx]; rfl
    have hb_a_obj :
        ((StacksBridge.mrSiteToSchemeStack C hTC).obj (EC.inv.functor.obj elb).x).base = b.unop := by
      rw [(StacksBridge.mrSiteToSchemeStack_map C hTC Φs.a).2.2, hPbx]; rfl
    have hπ_a_obj :
        ((StacksBridge.mrSiteToSchemeStack C hTC).obj (EC.inv.functor.obj elπ).x).base = π.U := by
      rw [(StacksBridge.mrSiteToSchemeStack_map C hTC Φl.a).2.2, hPπx]; rfl
    have hΦsa_base :
        HEq ((StacksBridge.mrSiteToSchemeStack C hTC).map Φs.a).base s := by
      have h1 := (StacksBridge.mrSiteToSchemeStack_map C hTC Φs.a).2.1
      have h2 := heq_left_hom
        (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
          (Limits.terminal.from T)).hom).obj hPVx)
        (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
          (Limits.terminal.from T)).hom).obj hPbx)
        (Functor.map_heq _ hPVx hPbx hΦsa)
      exact h1.trans (h2.trans (heq_of_eq hf_s'))
    have hΦla_base :
        HEq ((StacksBridge.mrSiteToSchemeStack C hTC).map Φl.a).base l := by
      have h1 := (StacksBridge.mrSiteToSchemeStack_map C hTC Φl.a).2.1
      have h2 := heq_left_hom
        (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
          (Limits.terminal.from T)).hom).obj hPVx)
        (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
          (Limits.terminal.from T)).hom).obj hPπx)
        (Functor.map_heq _ hPVx hPπx hΦla)
      exact h1.trans (h2.trans (heq_of_eq hf_l'))
    have heq_cg_fiber : ∀ {F : Pseudofunctor (LocallyDiscrete (Scheme.{u})ᵒᵖ) Cat.{u, u + 1}}
        {o₁ o₂ : F.CoGrothendieck}, o₁ = o₂ → HEq o₁.fiber o₂.fiber := by
      intro F o₁ o₂ h; subst h; rfl
    have hb_a_fib :
        HEq ((StacksBridge.mrSiteToSchemeStack C hTC).obj (EC.inv.functor.obj elb).x).fiber Eσ.snd := by
      have h_obj := (StacksBridge.mrSiteToSchemeStack_map C hTC Φs.a).2.2
      have h_snd_eq : q.app b wb = Eσ.snd.down.as := by
        show q.app b (τ.hom.app b (σ.hom.app b x)) = Eσ.snd.down.as
        rw [hqτσ b.unop, congrArg (fun a => a.down.as) (hq (σ.hom.app b x)), hqσ]
      have he : (EC.inv.functor.obj elb).x.left.obj = b.unop := by rw [hPbx]; rfl
      have hhom : HEq (EC.inv.functor.obj elb).x.hom.hom (q.app b wb) := by
        rw [hPbx]; exact HEq.rfl
      have h_fib_eq := heq_cg_fiber h_obj
      exact h_fib_eq.trans (heq_ulift_of_down he T (hhom.trans (heq_of_eq h_snd_eq)))
    have hπ_a_fib :
        HEq ((StacksBridge.mrSiteToSchemeStack C hTC).obj (EC.inv.functor.obj elπ).x).fiber z.snd := by
      have h_obj := (StacksBridge.mrSiteToSchemeStack_map C hTC Φl.a).2.2
      have h_snd_eq : q.app (op π.U) wπ = z.snd.down.as := by
        show q.app (op π.U) (τ.hom.app (op π.U) (σ.hom.app (op π.U) a0)) = z.snd.down.as
        rw [hqτσ π.U, congrArg (fun a => a.down.as) hzsnd]
      have he : (EC.inv.functor.obj elπ).x.left.obj = π.U := by rw [hPπx]; rfl
      have hhom : HEq (EC.inv.functor.obj elπ).x.hom.hom (q.app (op π.U) wπ) := by
        rw [hPπx]; exact HEq.rfl
      have h_fib_eq := heq_cg_fiber h_obj
      exact h_fib_eq.trans (heq_ulift_of_down he T (hhom.trans (heq_of_eq h_snd_eq)))
    have hy_nat_s : HEq (Sread.map (yC.map Φs.a)).fiber
        ((t𝒳.naturality s.op.toLoc).hom.toNatTrans.app Eσ.snd) := by
      refine hyUnfold_s.trans ?_
      have hxy := ULift.ext (Discrete.ext (Discrete.eq_of_hom ((StacksBridge.mrSiteToSchemeStack C hTC).map Φs.a).fiber))
      refine (h_comp_nat_of_disc _ ((StacksBridge.mrSiteToSchemeStack C hTC).map Φs.a).fiber _ hxy
        (by exact (by cases ((StacksBridge.mrSiteToSchemeStack C hTC).map Φs.a).fiber; rfl))).trans ?_
      exact heq_st_nat_hom t𝒳 hV_a_obj hb_a_obj hΦsa_base hb_a_fib
    have hy_nat_l : HEq (Sread.map (yC.map Φl.a)).fiber
        ((t𝒳.naturality l.op.toLoc).hom.toNatTrans.app z.snd) := by
      refine hyUnfold_l.trans ?_
      have hxy := ULift.ext (Discrete.ext (Discrete.eq_of_hom ((StacksBridge.mrSiteToSchemeStack C hTC).map Φl.a).fiber))
      refine (h_comp_nat_of_disc _ ((StacksBridge.mrSiteToSchemeStack C hTC).map Φl.a).fiber _ hxy
        (by exact (by cases ((StacksBridge.mrSiteToSchemeStack C hTC).map Φl.a).fiber; rfl))).trans ?_
      exact heq_st_nat_hom t𝒳 hV_a_obj hπ_a_obj hΦla_base hπ_a_fib
    -- Step 2: Identify `(Gfun.map Φs/l.b).fiber` with `pOver.left.naturality`.
    have hFb_fst : HEq Fb Eσ.fst :=
      heq_ulift_of_down hbaseb Ua (hFb_down.trans hE'σ_down)
    have hFπ_fst : HEq Fπ z.fst :=
      heq_ulift_of_down hbaseπ Ua (hFπ_down.trans (hE'π_down.trans hE0_down))
    have hG_nat_s : HEq (Sread.map (Gfun.map Φs.b)).fiber
        ((pOver.left.naturality s.op.toLoc).hom.toNatTrans.app Eσ.fst) := by
      refine hGunfold_s.trans ?_
      have hxy := ULift.ext (Discrete.ext (Discrete.eq_of_hom θs.fiber))
      refine (h_comp_nat_of_disc _ θs.fiber _ hxy
        (by cases h_eq : θs.fiber; rfl)).trans ?_
      exact heq_st_nat_hom pOver.left hbaseV hbaseb hθs_left hFb_fst
    have hG_nat_l : HEq (Sread.map (Gfun.map Φl.b)).fiber
        ((pOver.left.naturality l.op.toLoc).hom.toNatTrans.app z.fst) := by
      refine hGunfold_l.trans ?_
      have hxy := ULift.ext (Discrete.ext (Discrete.eq_of_hom θl.fiber))
      refine (h_comp_nat_of_disc _ θl.fiber _ hxy
        (by cases h_eq : θl.fiber; rfl)).trans ?_
      exact heq_st_nat_hom pOver.left hbaseV hbaseπ hθl_left hFπ_fst
    -- Step 3: Cancel `mapId.inv` against `mapComp (𝟙) f .inv` on the left leg of `hs_both`/`hl_both`.
    have hcancel_left : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y)
        {A B : 𝒳.X.toSchPseudofunctor.obj (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
        (w : A ⟶ B),
        (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (w ≫ (𝒳.X.toSchPseudofunctor.mapId (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).inv.toNatTrans.app B) ≫
          (𝒳.X.toSchPseudofunctor.mapComp (𝟙 (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)) f.op.toLoc).inv.toNatTrans.app B =
        (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map w ≫
          (𝒳.X.toSchPseudofunctor.map₂ (Bicategory.leftUnitor f.op.toLoc).inv).toNatTrans.app B := by
      intro X Y f A B w
      have hid := 𝒳.X.toSchPseudofunctor.mapComp_id_left_inv_app f.op.toLoc B
      have hmid :
          (𝒳.X.toSchPseudofunctor.mapId (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).inv.toNatTrans.app B ≫
            (𝒳.X.toSchPseudofunctor.mapId (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app B =
          𝟙 _ := by
        simp
      rw [hid, ← Category.assoc, ← Functor.map_comp, Category.assoc, hmid]
      congr 2
      exact Category.comp_id w
    -- Step 4: Both `L.iso.inv` and `R.iso.inv` are `HEq` to the common vertical target `Vtarget`.
    let A_V := (Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).fiber
    let V_obj := (Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).base.left.obj
    let Vtarget :=
      (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm)).symm.rec
        (motive := fun (X' : Scheme.{u}) (h : V_obj = X') =>
          {P : 𝒳.X.toSchPseudofunctor.obj (⟨op X'⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)} →
          (P ⟶ (𝒳.X.toSchPseudofunctor.map (eqToHom h.symm).op.toLoc).toFunctor.obj A_V) →
          (cast (congrArg
              (fun S : Scheme.{u} =>
                (𝒳.X.toSchPseudofunctor.obj (⟨op S⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ) : Type (u + 1)))
              h.symm)
            P ⟶ A_V))
        (fun {P} (left :
            P ⟶ (𝒳.X.toSchPseudofunctor.map (eqToHom (rfl : V_obj = V_obj)).op.toLoc).toFunctor.obj A_V) =>
          left ≫ (𝒳.X.toSchPseudofunctor.mapId (⟨op V_obj⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A_V)
        (Quiver.Hom.cast rfl hdom_eq (Sread.map isoV.hom).fiber)
    have h_whisk_heq_comp :
        ∀ {X X' Y : Scheme.{u}} (f : X ⟶ Y)
          (A : 𝒳.X.toSchPseudofunctor.obj (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ))
          (B : 𝒳.X.toSchPseudofunctor.obj (⟨op Y⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ))
          (gFiber : A ⟶ (𝒳.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj B)
          (e : X' = X)
          {P : 𝒳.X.toSchPseudofunctor.obj (⟨op X'⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)}
          (left : P ⟶ (𝒳.X.toSchPseudofunctor.map (eqToHom e).op.toLoc).toFunctor.obj A),
        HEq
          (e.symm.rec
            (motive := fun (X' : Scheme.{u}) (h : X = X') =>
              {P : 𝒳.X.toSchPseudofunctor.obj (⟨op X'⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)} →
              (P ⟶ (𝒳.X.toSchPseudofunctor.map (eqToHom h.symm).op.toLoc).toFunctor.obj A) →
              (cast (congrArg
                  (fun S : Scheme.{u} =>
                    (𝒳.X.toSchPseudofunctor.obj (⟨op S⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ) : Type (u + 1)))
                  h.symm)
                P ⟶
                (𝒳.X.toSchPseudofunctor.map ((𝟙 X ≫ f).op.toLoc)).toFunctor.obj B))
            (fun {P} (left :
                P ⟶ (𝒳.X.toSchPseudofunctor.map (eqToHom (rfl : X = X)).op.toLoc).toFunctor.obj A) =>
              left ≫
                ((𝒳.X.toSchPseudofunctor.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A ≫
                  gFiber ≫ eqToHom (congrArg (fun k : X ⟶ Y =>
                    (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj B) (Category.id_comp f).symm)))
            left)
          ((e.symm.rec
            (motive := fun (X' : Scheme.{u}) (h : X = X') =>
              {P : 𝒳.X.toSchPseudofunctor.obj (⟨op X'⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)} →
              (P ⟶ (𝒳.X.toSchPseudofunctor.map (eqToHom h.symm).op.toLoc).toFunctor.obj A) →
              (cast (congrArg
                  (fun S : Scheme.{u} =>
                    (𝒳.X.toSchPseudofunctor.obj (⟨op S⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ) : Type (u + 1)))
                  h.symm)
                P ⟶ A))
            (fun {P} (left :
                P ⟶ (𝒳.X.toSchPseudofunctor.map (eqToHom (rfl : X = X)).op.toLoc).toFunctor.obj A) =>
              left ≫ (𝒳.X.toSchPseudofunctor.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A)
            left) ≫ gFiber) := by
      intro X X' Y f A B gFiber e P left
      cases e
      simp only [eqToHom_refl]
      have hassoc :
          left ≫ (𝒳.X.toSchPseudofunctor.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A ≫
            gFiber ≫ eqToHom (congrArg (fun k : X ⟶ Y =>
              (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj B) (Category.id_comp f).symm) =
          ((left ≫ (𝒳.X.toSchPseudofunctor.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A) ≫
            gFiber) ≫ eqToHom (congrArg (fun k : X ⟶ Y =>
              (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj B) (Category.id_comp f).symm) :=
        calc
          _ = (left ≫ (𝒳.X.toSchPseudofunctor.mapId (⟨op X⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app A) ≫
                (gFiber ≫ eqToHom _) := (Category.assoc _ _ _).symm
          _ = _ := (Category.assoc _ _ _).symm
      exact (heq_of_eq hassoc).trans (heq_comp_eqToHom_r _ _)
    have hs_rhs_pin : HEq (Sread.map (yC.map Φs.a ≫ isoB.hom)).fiber
        (Vtarget ≫ (Sread.map (Gfun.map Φs.b)).fiber) :=
      hs_expL.trans (hs_pin.trans (h_whisk_heq_comp
        (Sread.map (Gfun.map Φs.b)).base.left.hom
        A_V
        (Sread.obj (Gfun.obj (EC.inv.functor.obj elb).y)).fiber
        (Sread.map (Gfun.map Φs.b)).fiber
        (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))
        (Quiver.Hom.cast rfl hdom_eq (Sread.map isoV.hom).fiber)))
    have hl_rhs_pin : HEq (Sread.map (yC.map Φl.a ≫ isoPi.hom)).fiber
        (Vtarget ≫ (Sread.map (Gfun.map Φl.b)).fiber) :=
      hl_expL.trans (hl_pin.trans (h_whisk_heq_comp
        (Sread.map (Gfun.map Φl.b)).base.left.hom
        A_V
        (Sread.obj (Gfun.obj (EC.inv.functor.obj elπ).y)).fiber
        (Sread.map (Gfun.map Φl.b)).fiber
        (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm))
        (Quiver.Hom.cast rfl hdom_eq (Sread.map isoV.hom).fiber)))
    have h_yC_base_s : HEq (Sread.map (yC.map Φs.a)).base.left.hom s := by
      have h1 : HEq (Sread.map (yC.map Φs.a)).base
          ((Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
            (Limits.terminal.from T)).hom).map Φs.a) := by
        rw [StacksBridge.toCatFiberedInGroupoidsToObj_map_base]
        have hcongr := Functor.congr_hom hyC Φs.a
        exact (heq_conj _ _ _).trans ((heq_of_eq hcongr).trans (heq_conj _ _ _))
      have h2 := heq_left_hom
        (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
          (Limits.terminal.from T)).hom).obj hPVx)
        (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
          (Limits.terminal.from T)).hom).obj hPbx)
        (Functor.map_heq _ hPVx hPbx hΦsa)
      exact (heq_left_hom (hVx.trans (EC.inv.functor.obj elV).hx.symm)
        (hBx.trans (EC.inv.functor.obj elb).hx.symm) h1).trans (h2.trans (heq_of_eq hf_s'))
    have h_yC_base_l : HEq (Sread.map (yC.map Φl.a)).base.left.hom l := by
      have h1 : HEq (Sread.map (yC.map Φl.a)).base
          ((Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
            (Limits.terminal.from T)).hom).map Φl.a) := by
        rw [StacksBridge.toCatFiberedInGroupoidsToObj_map_base]
        have hcongr := Functor.congr_hom hyC Φl.a
        exact (heq_conj _ _ _).trans ((heq_of_eq hcongr).trans (heq_conj _ _ _))
      have h2 := heq_left_hom
        (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
          (Limits.terminal.from T)).hom).obj hPVx)
        (congrArg (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
          (Limits.terminal.from T)).hom).obj hPπx)
        (Functor.map_heq _ hPVx hPπx hΦla)
      exact (heq_left_hom (hVx.trans (EC.inv.functor.obj elV).hx.symm)
        (hπx.trans (EC.inv.functor.obj elπ).hx.symm) h1).trans (h2.trans (heq_of_eq hf_l'))
    -- Endpoint identifications for `heq_cancel_left_step` and `h_rhs_step`.
    have heq_t𝒳_app : ∀ {S₁ S₂ : Scheme.{u}} (e : S₁ = S₂)
        {x₁ : ULift.{u + 1} (Discrete (S₁ ⟶ T))} {x₂ : ULift.{u + 1} (Discrete (S₂ ⟶ T))},
        HEq x₁ x₂ →
        HEq ((t𝒳.app ⟨op S₁⟩).toFunctor.obj x₁) ((t𝒳.app ⟨op S₂⟩).toFunctor.obj x₂) := by
      intro S₁ S₂ e x₁ x₂ h; subst e; cases h; rfl
    have heq_p_app : ∀ {S₁ S₂ : Scheme.{u}} (e : S₁ = S₂)
        {x₁ : ULift.{u + 1} (Discrete (S₁ ⟶ Ua))} {x₂ : ULift.{u + 1} (Discrete (S₂ ⟶ Ua))},
        HEq x₁ x₂ →
        HEq ((pOver.left.app ⟨op S₁⟩).toFunctor.obj x₁) ((pOver.left.app ⟨op S₂⟩).toFunctor.obj x₂) := by
      intro S₁ S₂ e x₁ x₂ h; subst e; cases h; rfl
    have hV_a_fib :
        HEq ((StacksBridge.mrSiteToSchemeStack C hTC).obj (EC.inv.functor.obj elV).x).fiber L.snd := by
      have h_obj := (StacksBridge.mrSiteToSchemeStack_map C hTC Φs.a).1
      have h_snd_eq : q.app (op V) wV = L.snd.down.as := by
        show q.app (op V) (τ.hom.app (op V) (σ.hom.app (op V) (F.map s.op x))) = s ≫ Eσ.snd.down.as
        rw [hqτσ V, congrArg (fun a => a.down.as) (hq (σ.hom.app b x)), hqσ, hqnat s x]
      have he : (EC.inv.functor.obj elV).x.left.obj = V := by rw [hPVx]; rfl
      have hhom : HEq (EC.inv.functor.obj elV).x.hom.hom (q.app (op V) wV) := by
        rw [hPVx]; exact HEq.rfl
      exact (heq_cg_fiber h_obj).trans (heq_ulift_of_down he T (hhom.trans (heq_of_eq h_snd_eq)))
    have heq_bf_fiber :
        ∀ {o₁ o₂ : StacksBridge.ToBigFppfObj C (⊤_ Scheme.{u}) hSC 𝒳},
          o₁ = o₂ → HEq o₁.fiber o₂.fiber := by
      intro o₁ o₂ h; subst h; rfl
    have hAt_L : HEq (Sread.obj (yC.obj (EC.inv.functor.obj elV).x)).fiber
        ((t𝒳.app ⟨op V⟩).toFunctor.obj L.snd) := by
      refine (heq_bf_fiber ((hylinkC (EC.inv.functor.obj elV).x).trans
        (StacksBridge.mrPointFunctor_obj C (⊤_ Scheme.{u}) hSC 𝒳 hTC
          (Limits.terminal.from T) t𝒳 ht𝒳 (EC.inv.functor.obj elV).x))).trans ?_
      exact heq_t𝒳_app (by rw [hPVx]; rfl) (heq_ulift_of_down (by rw [hPVx]; rfl) T
        (by
          have h_snd_eq : q.app (op V) wV = L.snd.down.as := by
            show q.app (op V) (τ.hom.app (op V) (σ.hom.app (op V) (F.map s.op x))) = s ≫ Eσ.snd.down.as
            rw [hqτσ V, congrArg (fun a => a.down.as) (hq (σ.hom.app b x)), hqσ, hqnat s x]
          have hhom : HEq (EC.inv.functor.obj elV).x.hom.hom (q.app (op V) wV) := by
            rw [hPVx]; exact HEq.rfl
          exact hhom.trans (heq_of_eq h_snd_eq)))
    have hAt_R : HEq (Sread.obj (yC.obj (EC.inv.functor.obj elV).x)).fiber
        ((t𝒳.app ⟨op V⟩).toFunctor.obj R.snd) := by
      rw [← hsnd]; exact hAt_L
    have hBt_s : HEq (Sread.obj (yC.obj (EC.inv.functor.obj elb).x)).fiber
        ((t𝒳.app ⟨op b.unop⟩).toFunctor.obj Eσ.snd) := by
      refine (heq_bf_fiber ((hylinkC (EC.inv.functor.obj elb).x).trans
        (StacksBridge.mrPointFunctor_obj C (⊤_ Scheme.{u}) hSC 𝒳 hTC
          (Limits.terminal.from T) t𝒳 ht𝒳 (EC.inv.functor.obj elb).x))).trans ?_
      exact heq_t𝒳_app (by rw [hPbx]; rfl) (heq_ulift_of_down (by rw [hPbx]; rfl) T
        (by
          have h_snd_eq : q.app b wb = Eσ.snd.down.as := by
            show q.app b (τ.hom.app b (σ.hom.app b x)) = Eσ.snd.down.as
            rw [hqτσ b.unop, congrArg (fun a => a.down.as) (hq (σ.hom.app b x)), hqσ]
          have hhom : HEq (EC.inv.functor.obj elb).x.hom.hom (q.app b wb) := by
            rw [hPbx]; exact HEq.rfl
          exact hhom.trans (heq_of_eq h_snd_eq)))
    have hBt_l : HEq (Sread.obj (yC.obj (EC.inv.functor.obj elπ).x)).fiber
        ((t𝒳.app ⟨op π.U⟩).toFunctor.obj z.snd) := by
      refine (heq_bf_fiber ((hylinkC (EC.inv.functor.obj elπ).x).trans
        (StacksBridge.mrPointFunctor_obj C (⊤_ Scheme.{u}) hSC 𝒳 hTC
          (Limits.terminal.from T) t𝒳 ht𝒳 (EC.inv.functor.obj elπ).x))).trans ?_
      exact heq_t𝒳_app (by rw [hPπx]; rfl) (heq_ulift_of_down (by rw [hPπx]; rfl) T
        (by
          have h_snd_eq : q.app (op π.U) wπ = z.snd.down.as := by
            show q.app (op π.U) (τ.hom.app (op π.U) (σ.hom.app (op π.U) a0)) = z.snd.down.as
            rw [hqτσ π.U, congrArg (fun a => a.down.as) hzsnd]
          have hhom : HEq (EC.inv.functor.obj elπ).x.hom.hom (q.app (op π.U) wπ) := by
            rw [hPπx]; exact HEq.rfl
          exact hhom.trans (heq_of_eq h_snd_eq)))
    have hFV_L : HEq FV L.fst :=
      heq_ulift_of_down hbaseV Ua hLf.symm
    have hFV_R : HEq FV R.fst :=
      heq_ulift_of_down hbaseV Ua hRf.symm
    have hAs_L : HEq A_V ((pOver.left.app ⟨op V⟩).toFunctor.obj L.fst) := by
      have hobj := heq_bf_fiber (Functor.congr_obj hGcomp (EC.inv.functor.obj elV).y)
      have hfib := StacksBridge.toBigFppfFunctor_obj_fiber C (⊤_ Scheme.{u}) hSC pOver
        (Sscheme.obj (EC.inv.functor.obj elV).y)
      exact (hobj.trans hfib).trans (heq_p_app hbaseV hFV_L)
    have hAs_R : HEq A_V ((pOver.left.app ⟨op V⟩).toFunctor.obj R.fst) := by
      rw [← hfst]; exact hAs_L
    have hBs_s : HEq (Sread.obj (Gfun.obj (EC.inv.functor.obj elb).y)).fiber
        ((pOver.left.app ⟨op b.unop⟩).toFunctor.obj Eσ.fst) := by
      have hobj := heq_bf_fiber (Functor.congr_obj hGcomp (EC.inv.functor.obj elb).y)
      have hfib := StacksBridge.toBigFppfFunctor_obj_fiber C (⊤_ Scheme.{u}) hSC pOver
        (Sscheme.obj (EC.inv.functor.obj elb).y)
      exact (hobj.trans hfib).trans (heq_p_app hbaseb hFb_fst)
    have hBs_l : HEq (Sread.obj (Gfun.obj (EC.inv.functor.obj elπ).y)).fiber
        ((pOver.left.app ⟨op π.U⟩).toFunctor.obj z.fst) := by
      have hobj := heq_bf_fiber (Functor.congr_obj hGcomp (EC.inv.functor.obj elπ).y)
      have hfib := StacksBridge.toBigFppfFunctor_obj_fiber C (⊤_ Scheme.{u}) hSC pOver
        (Sscheme.obj (EC.inv.functor.obj elπ).y)
      exact (hobj.trans hfib).trans (heq_p_app hbaseπ hFπ_fst)
    have h_By_obj : (Sread.obj (Gfun.obj (EC.inv.functor.obj elb).y)).base.left.obj = b.unop := by
      rw [hBy]; exact (congrArg (fun x => x.left.obj) hGmb).symm.trans hbaseb
    have h_πy_obj : (Sread.obj (Gfun.obj (EC.inv.functor.obj elπ).y)).base.left.obj = π.U := by
      rw [hπy]; exact (congrArg (fun x => x.left.obj) hGmπ).symm.trans hbaseπ
    have h_Vy_obj : (Sread.obj (Gfun.obj (EC.inv.functor.obj elV).y)).base.left.obj = V := by
      rw [hVy]; exact (congrArg (fun x => x.left.obj) hGmV).symm.trans hbaseV
    have hB_id_heq : HEq (Sread.map isoB.hom).base.left.hom (𝟙 b.unop) :=
      heq_id_base_left hBx hBy h_By_obj hIsoB_base
    have hπ_id_heq : HEq (Sread.map isoPi.hom).base.left.hom (𝟙 π.U) :=
      heq_id_base_left hπx hπy h_πy_obj hIsoPi_base
    have hVx_obj : (Sread.obj (yC.obj (EC.inv.functor.obj elV).x)).base.left.obj = V := by
      rw [hVx, ← hVy]; exact h_Vy_obj
    have hBx_obj : (Sread.obj (yC.obj (EC.inv.functor.obj elb).x)).base.left.obj = b.unop := by
      rw [hBx, ← hBy]; exact h_By_obj
    have hπx_obj : (Sread.obj (yC.obj (EC.inv.functor.obj elπ).x)).base.left.obj = π.U := by
      rw [hπx, ← hπy]; exact h_πy_obj
    have hVt_L_dom_heq :
        HEq (cast (congrArg
            (fun S : Scheme.{u} =>
              (𝒳.X.toSchPseudofunctor.obj (⟨op S⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ) : Type (u + 1)))
            (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm)))
          (Sread.obj (yC.obj (EC.inv.functor.obj elV).x)).fiber)
          ((t𝒳.app ⟨op V⟩).toFunctor.obj L.snd) :=
      (cast_heq _ _).trans hAt_L
    have hL_target : HEq L.iso.inv Vtarget := by
      have h_b_fib' : HEq (Sread.map isoB.hom).fiber
          (Eσ.iso.inv ≫
            (𝒳.X.toSchPseudofunctor.mapId (⟨op b.unop⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).inv.toNatTrans.app
              ((pOver.left.app ⟨op b.unop⟩).toFunctor.obj Eσ.fst)) := hb_fib
      have h_lhs := heq_cancel_left_step 𝒳.X.toSchPseudofunctor s
        hVx_obj hBx_obj h_By_obj h_yC_base_s hAt_L hBt_s hBs_s hy_nat_s hB_id_heq
        (isoB' := (Sread.map isoB.hom).fiber) (w := Eσ.iso.inv) h_b_fib'
      have h_V_eq : V_obj = V := h_Vy_obj
      have h_G_base_s : HEq (Sread.map (Gfun.map Φs.b)).base.left.hom s :=
        heq_G_base_left pOver Sread Sscheme Gfun hGcomp Φs.b hθs_left
      obtain ⟨v_s, hv_s⟩ := heq_cast_hom (P := 𝒳.X.toSchPseudofunctor) h_V_eq hVt_L_dom_heq hAs_L Vtarget
      have h_rhs := heq_rhs_step 𝒳.X.toSchPseudofunctor s h_V_eq h_By_obj h_G_base_s
        hVt_L_dom_heq hAs_L hBs_s hv_s hG_nat_s
      have h_sq := h_lhs.symm.trans (hs_expL.symm.trans (hs_rhs_pin.trans h_rhs))
      have h_solved := heq_solve_inv 𝒳.X.toSchPseudofunctor s
        ((t𝒳.naturality s.op.toLoc).hom.toNatTrans.app Eσ.snd) Eσ.iso.inv
        ((Cat.Hom.toNatIso (pOver.left.naturality s.op.toLoc)).app Eσ.fst) v_s h_sq
      exact (heq_of_eq (twoFiberProduct_mapIso_inv_eq pOver.left t𝒳 s Eσ)).trans
        (h_solved.trans hv_s.symm)
    have hR_target : HEq R.iso.inv Vtarget := by
      have h_π_fib' : HEq (Sread.map isoPi.hom).fiber
          (z.iso.inv ≫
            (𝒳.X.toSchPseudofunctor.mapId (⟨op π.U⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).inv.toNatTrans.app
              ((pOver.left.app ⟨op π.U⟩).toFunctor.obj z.fst)) := hπ_fib
      have h_lhs := heq_cancel_left_step 𝒳.X.toSchPseudofunctor l
        hVx_obj hπx_obj h_πy_obj h_yC_base_l hAt_R hBt_l hBs_l hy_nat_l hπ_id_heq
        (isoB' := (Sread.map isoPi.hom).fiber) (w := z.iso.inv) h_π_fib'
      have h_V_eq : V_obj = V := h_Vy_obj
      have h_G_base_l : HEq (Sread.map (Gfun.map Φl.b)).base.left.hom l :=
        heq_G_base_left pOver Sread Sscheme Gfun hGcomp Φl.b hθl_left
      have hVt_R_dom_heq :
          HEq (cast (congrArg
              (fun S : Scheme.{u} =>
                (𝒳.X.toSchPseudofunctor.obj (⟨op S⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ) : Type (u + 1)))
              (congrArg (fun b => b.left.obj) (hVx.trans hVy.symm)))
            (Sread.obj (yC.obj (EC.inv.functor.obj elV).x)).fiber)
            ((t𝒳.app ⟨op V⟩).toFunctor.obj R.snd) := by
        rw [← hsnd]; exact hVt_L_dom_heq
      obtain ⟨v_l, hv_l⟩ := heq_cast_hom (P := 𝒳.X.toSchPseudofunctor) h_V_eq
        hVt_R_dom_heq hAs_R Vtarget
      have h_rhs := heq_rhs_step 𝒳.X.toSchPseudofunctor l h_V_eq h_πy_obj h_G_base_l
        hVt_R_dom_heq hAs_R hBs_l hv_l hG_nat_l
      have h_sq := h_lhs.symm.trans (hl_expL.symm.trans (hl_rhs_pin.trans h_rhs))
      have h_solved := heq_solve_inv 𝒳.X.toSchPseudofunctor l
        ((t𝒳.naturality l.op.toLoc).hom.toNatTrans.app z.snd) z.iso.inv
        ((Cat.Hom.toNatIso (pOver.left.naturality l.op.toLoc)).app z.fst) v_l h_sq
      exact (heq_of_eq (twoFiberProduct_mapIso_inv_eq pOver.left t𝒳 l z)).trans
        (h_solved.trans hv_l.symm)
    exact hL_target.trans hR_target.symm
  exact ⟨hfst, hsnd, hheq⟩

/-- mkIso compatibility from equality of structure isos after eqToHom transport of the components. -/
private theorem categoricalPullback_compat_of_iso_hom_eq
    {A : Type*} {B : Type*} {C : Type*}
    [Category A] [Category B] [Category C]
    {F : A ⥤ B} {G : C ⥤ B} {x y : CategoricalPullback F G}
    (hfst : x.fst = y.fst) (hsnd : x.snd = y.snd)
    (hisos : x.iso.hom =
      eqToHom (congrArg F.obj hfst) ≫ y.iso.hom ≫ eqToHom (congrArg G.obj hsnd).symm) :
    F.map (eqToHom hfst) ≫ y.iso.hom = x.iso.hom ≫ G.map (eqToHom hsnd) := by
  simp only [eqToHom_map]
  rw [hisos, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin_transport"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePinTransport
    (W0 : StackInGroupoids.{u}) (Ua : Scheme.{u})
    (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (h𝒳 : 𝒳.X = W0)
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hlink : HEq pOver.left p)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
    (T : Scheme.{u}) (hT : B.Contains T)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (t𝒳 : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ht𝒳eq : HEq t𝒳 t)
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
    (G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT G)
    (hequiv : Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
          (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p
        y
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
      (Stacks.CategoryTheory.presheafOfCategories (G ⋙ typeToCat)).p))
    (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj T) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hiso : Nonempty ((StacksBridge.spaceRestriction B T hT F q).toFunctor ≅ G))
    (hlarge : ∀ (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
      (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
      (hT' : B'.Contains T)
      (y' : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
      (hy' : y' ⋙ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p =
        Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
      (hylink' : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
          (y'.obj W) =
        (StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W),
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
          y'
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
        (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).p))
    (y0 : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
    (hy0 : y0 ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T)).hom)
    (hylink0 : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).obj
        (y0.obj W) =
      (StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
    (hy0eq : y0 ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳 =
      StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 hT
        (Limits.terminal.from T) t𝒳 ht𝒳)
    (E0 : Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT
          (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p
        y0
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
      (Stacks.CategoryTheory.presheafOfCategories
        ((StacksBridge.spaceRestriction B T hT F q).toFunctor ⋙ typeToCat)).p)
    (z : CategoricalPullback (p.app ⟨op π.U⟩).toFunctor (t.app ⟨op π.U⟩).toFunctor)
    (hzsnd : z.snd =
      (show ULift.{u + 1} (Discrete (π.U ⟶ T))
        from ⟨⟨q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U))⟩⟩))
    (hzform :
      HEq z.fst
        ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
          (E0.inv.functor.obj
            ⟨Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U))),
              Discrete.mk ⟨π.a.app (op π.U) (𝟙 π.U),
                  (StacksBridge.mem_spaceRestriction_iff B T hT F q
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U)))))
                    (π.a.app (op π.U) (𝟙 π.U))).2 rfl⟩⟩).y).fiber ∧
      HEq
        ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).map
          (E0.inv.functor.obj
            ⟨Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U))),
              Discrete.mk ⟨π.a.app (op π.U) (𝟙 π.U),
                  (StacksBridge.mem_spaceRestriction_iff B T hT F q
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hπ (q.app (op π.U) (π.a.app (op π.U) (𝟙 π.U)))))
                    (π.a.app (op π.U) (𝟙 π.U))).2 rfl⟩⟩).iso.hom).fiber
        (z.iso.inv ≫
          (Cat.Hom.toNatIso
            (W0.toSchPseudofunctor.mapId (.mk (op π.U)))).inv.app
            ((p.app ⟨op π.U⟩).toFunctor.obj z.fst)))
    (b : Scheme.{u}ᵒᵖ)
    (e : (Pseudofunctor.ofPresheaf F).obj ⟨b⟩ ⥤
      CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
    (he : e.IsEquivalence)
    (hq : ∀ x : F.obj b, (e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).snd =
      (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨q.app b x⟩⟩))
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
      (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
      (hT' : B'.Contains T) (hb : B'.Contains b.unop)
      (y' : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T))) ⥤
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
      (hy' : y' ⋙ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p =
        Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
      (hylink' : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
          (y'.obj W) =
        (StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
      (hy'eq : y' ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳 =
        StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
          (Limits.terminal.from T) t𝒳 ht𝒳)
      (E' : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
          y'
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
        (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction B' T hT' F q).toFunctor ⋙ typeToCat)).p)
    (hformx : ∀ x : F.obj b,
        HEq (e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).fst
          ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b x),
              Discrete.mk ⟨x, (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b x))) x).2 rfl⟩⟩).y).fiber ∧
        HEq
          ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b x),
              Discrete.mk ⟨x, (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hb (q.app b x))) x).2 rfl⟩⟩).iso.hom).fiber
          ((e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).iso.inv ≫
            (Cat.Hom.toNatIso
              (W0.toSchPseudofunctor.mapId (.mk b))).inv.app
              ((p.app ⟨b⟩).toFunctor.obj
                (e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨x⟩⟩)).fst)))
    (σ : F ≅ F) (hσq : σ.hom ≫ q = q) (hσinv : σ.inv ≫ q = q)
    (halign1 : ∀ (W : Scheme.{u}) (hWB : B.Contains W) (w : F.obj (op W)),
        HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB) (q.app (op W) (σ.hom.app (op W) w)),
              Discrete.mk ⟨σ.hom.app (op W) w,
                  (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                    (op (Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB) (q.app (op W) (σ.hom.app (op W) w)))) (σ.hom.app (op W) w)).2 rfl⟩⟩).y).fiber
          ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (E0.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w),
              Discrete.mk ⟨w,
                  (StacksBridge.mem_spaceRestriction_iff B T hT F q
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩⟩).y).fiber ∧
        HEq ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB) (q.app (op W) (σ.hom.app (op W) w)),
              Discrete.mk ⟨σ.hom.app (op W) w,
                  (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                    (op (Stacks.AlgebraicGeometry.siteObject B' T hT' (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hBB' hWB) (q.app (op W) (σ.hom.app (op W) w)))) (σ.hom.app (op W) w)).2 rfl⟩⟩).iso.hom).fiber
          ((StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳).map
            (E0.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w),
              Discrete.mk ⟨w,
                  (StacksBridge.mem_spaceRestriction_iff B T hT F q
                    (op (Stacks.AlgebraicGeometry.siteObject B T hT hWB (q.app (op W) w))) w).2 rfl⟩⟩).iso.hom).fiber)
    (halign2 : ∀ (C : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSC : C.Contains (⊤_ Scheme.{u}))
        (hB'C : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B' C)
        (hTC : C.Contains T)
      (yC : Over (Over.left (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC (Limits.terminal.from T))) ⥤
        (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.obj)
      (hyC : yC ⋙ (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.p =
        Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC (Limits.terminal.from T)).hom)
      (hylinkC : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC 𝒳).obj
          (yC.obj W) =
        (StacksBridge.mrPointFunctor C (⊤_ Scheme.{u}) hSC 𝒳 hTC
          (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
      (hyCeq : yC ⋙ StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC 𝒳 =
        StacksBridge.mrPointFunctor C (⊤_ Scheme.{u}) hSC 𝒳 hTC
          (Limits.terminal.from T) t𝒳 ht𝒳)
      (EC : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject C (⊤_ Scheme.{u}) hSC hTC
            (Limits.terminal.from T)).hom)
          (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids C (⊤_ Scheme.{u}) hSC 𝒳).val.p
          yC
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap C (⊤_ Scheme.{u}) hSC pOver)))
        (Stacks.CategoryTheory.presheafOfCategories
          ((StacksBridge.spaceRestriction C T hTC F q).toFunctor ⋙ typeToCat)).p),
        ∃ τ : F ≅ F, τ.hom ≫ q = q ∧ τ.inv ≫ q = q ∧
          ∀ (W : Scheme.{u}) (hWB' : B'.Contains W) (w : F.obj (op W)),
            HEq ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (EC.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject C T hTC (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hB'C hWB') (q.app (op W) (τ.hom.app (op W) w)),
              Discrete.mk ⟨τ.hom.app (op W) w,
                  (StacksBridge.mem_spaceRestriction_iff C T hTC F q
                    (op (Stacks.AlgebraicGeometry.siteObject C T hTC (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hB'C hWB') (q.app (op W) (τ.hom.app (op W) w)))) (τ.hom.app (op W) w)).2 rfl⟩⟩).y).fiber
              ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hWB' (q.app (op W) w),
              Discrete.mk ⟨w,
                  (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                    (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hWB' (q.app (op W) w))) w).2 rfl⟩⟩).y).fiber ∧
            HEq ((StacksBridge.toCatFiberedInGroupoidsToObj C (⊤_ Scheme.{u}) hSC 𝒳).map
            (EC.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject C T hTC (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hB'C hWB') (q.app (op W) (τ.hom.app (op W) w)),
              Discrete.mk ⟨τ.hom.app (op W) w,
                  (StacksBridge.mem_spaceRestriction_iff C T hTC F q
                    (op (Stacks.AlgebraicGeometry.siteObject C T hTC (Stacks.AlgebraicGeometry.Space.BigFppfSite.contains_of_isContained hB'C hWB') (q.app (op W) (τ.hom.app (op W) w)))) (τ.hom.app (op W) w)).2 rfl⟩⟩).iso.hom).fiber
              ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
            (E'.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hWB' (q.app (op W) w),
              Discrete.mk ⟨w,
                  (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                    (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hWB' (q.app (op W) w))) w).2 rfl⟩⟩).iso.hom).fiber) :
    ∀ (x : F.obj b) (V : Scheme.{u}) (s : V ⟶ b.unop) (l : V ⟶ π.U),
        F.map s.op x = π.a.app (op V) l →
          Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t s.op).obj
            (e.obj (show ULift.{u + 1} (Discrete (F.obj b))
              from ⟨⟨σ.hom.app b x⟩⟩)) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t l.op).obj z) := by
  intro x V s l hl
  obtain ⟨hfst, hsnd, hheq⟩ := finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePinTransportFstSnd
      W0 Ua p 𝒳 h𝒳 pOver hlink B hSB hUa T hT t t𝒳 ht𝒳eq ht𝒳 y hy hylink G hG hequiv F hF q π hπ
      hiso hlarge y0 hy0 hylink0 hy0eq E0 z hzsnd hzform b e he hq B' hSB' hBB' hT' hb y' hy'
      hylink' hy'eq E' hformx σ hσq hσinv halign1 halign2 x V s l hl
  set Eσ := e.obj (show ULift.{u + 1} (Discrete (F.obj b)) from ⟨⟨σ.hom.app b x⟩⟩)
  set L := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t s.op).obj Eσ
  set R := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t l.op).obj z
  have hA : (p.app (.mk (op V))).toFunctor.obj L.fst =
      (p.app (.mk (op V))).toFunctor.obj R.fst :=
    congrArg (p.app (.mk (op V))).toFunctor.obj hfst
  have hB : (t.app (.mk (op V))).toFunctor.obj L.snd =
      (t.app (.mk (op V))).toFunctor.obj R.snd :=
    congrArg (t.app (.mk (op V))).toFunctor.obj hsnd
  have hisos :
      L.iso.hom =
        eqToHom hA ≫ R.iso.hom ≫ eqToHom hB.symm :=
    Stacks.AlgebraicGeometry.iso_hom_eq_of_heq L.iso R.iso hA hB hheq
  exact ⟨CategoricalPullback.mkIso (eqToIso hfst) (eqToIso hsnd)
    (categoricalPullback_compat_of_iso_hom_eq hfst hsnd hisos)⟩


end HodgeAtoms.Stack
