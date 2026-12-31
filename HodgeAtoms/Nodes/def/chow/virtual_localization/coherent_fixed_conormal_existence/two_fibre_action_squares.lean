module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.shear_pasting
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.bicategory_square_cells
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Every two morphisms in `(schemeStack S).toSchPseudofunctor.obj b` are equal. -/
theorem schemeStack_hom_subsingleton {S : Scheme.{u}} (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {u v : (schemeStack S).toSchPseudofunctor.obj b} (p q : u ⟶ v) : p = q := by
  rcases p with ⟨p⟩; rcases q with ⟨q⟩
  exact congrArg _ (Subsingleton.elim p q)

/-- The isomorphism of functors on the fibre over `V` given by isomorphisms of the two projections
of a 2-fibre product over a scheme. -/
private def twoFibreProductHomComponent {S : Scheme.{u}} {A B K : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A (schemeStack S))
    (g : StackInGroupoids.Hom B (schemeStack S))
    {φ₁ φ₂ : StackInGroupoids.Hom K (twoFibreProductStack f g)}
    (α₁ : Cell(K, A; φ₁.vcomp (TauCeti.Stack.twoFiberProduct.fst f g),
      φ₂.vcomp (TauCeti.Stack.twoFiberProduct.fst f g)))
    (α₂ : Cell(K, B; φ₁.vcomp (TauCeti.Stack.twoFiberProduct.snd f g),
      φ₂.vcomp (TauCeti.Stack.twoFiberProduct.snd f g)))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) : (φ₁.app V).toFunctor ≅ (φ₂.app V).toFunctor :=
  NatIso.ofComponents
    (fun k => Limits.CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₁ V)).app k)
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₂ V)).app k)
      (schemeStack_hom_subsingleton V _ _))
    (fun {k₁ k₂} u => by
      apply Limits.CategoricalPullback.hom_ext
      · exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₁ V)).hom.naturality u
      · exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α₂ V)).hom.naturality u)

private theorem twoFibreProductHomComponent_fst {S : Scheme.{u}} {A B K : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A (schemeStack S))
    (g : StackInGroupoids.Hom B (schemeStack S))
    {φ₁ φ₂ : StackInGroupoids.Hom K (twoFibreProductStack f g)}
    (α₁ : Cell(K, A; φ₁.vcomp (TauCeti.Stack.twoFiberProduct.fst f g),
      φ₂.vcomp (TauCeti.Stack.twoFiberProduct.fst f g)))
    (α₂ : Cell(K, B; φ₁.vcomp (TauCeti.Stack.twoFiberProduct.snd f g),
      φ₂.vcomp (TauCeti.Stack.twoFiberProduct.snd f g)))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.toSchPseudofunctor.obj V) :
    ((twoFibreProductHomComponent f g α₁ α₂ V).hom.app k).fst =
      (α₁.hom.as.app V).toNatTrans.app k := by
  simp only [twoFibreProductHomComponent, NatIso.ofComponents_hom_app,
    Limits.CategoricalPullback.mkIso_hom_fst, Iso.app_hom, Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom]

private theorem twoFibreProductHomComponent_snd {S : Scheme.{u}} {A B K : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A (schemeStack S))
    (g : StackInGroupoids.Hom B (schemeStack S))
    {φ₁ φ₂ : StackInGroupoids.Hom K (twoFibreProductStack f g)}
    (α₁ : Cell(K, A; φ₁.vcomp (TauCeti.Stack.twoFiberProduct.fst f g),
      φ₂.vcomp (TauCeti.Stack.twoFiberProduct.fst f g)))
    (α₂ : Cell(K, B; φ₁.vcomp (TauCeti.Stack.twoFiberProduct.snd f g),
      φ₂.vcomp (TauCeti.Stack.twoFiberProduct.snd f g)))
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : K.toSchPseudofunctor.obj V) :
    ((twoFibreProductHomComponent f g α₁ α₂ V).hom.app k).snd =
      (α₂.hom.as.app V).toNatTrans.app k := by
  simp only [twoFibreProductHomComponent, NatIso.ofComponents_hom_app,
    Limits.CategoricalPullback.mkIso_hom_snd, Iso.app_hom, Cat.Hom.toNatIso_hom,
    Pseudofunctor.StrongTrans.isoApp_hom]

/-- Universal property of a 2-fibre product over `schemeStack S` for invertible modifications:
given `φ₁, φ₂ : K ⟶ twoFibreProduct f g` and isomorphisms on the two projections, there is a
unique invertible modification `φ₁ ≅ φ₂` inducing them. -/
def twoFibreProductHomIso {S : Scheme.{u}} {A B K : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A (schemeStack S))
    (g : StackInGroupoids.Hom B (schemeStack S))
    {φ₁ φ₂ : StackInGroupoids.Hom K (twoFibreProductStack f g)}
    (α₁ : Cell(K, A; φ₁.vcomp (TauCeti.Stack.twoFiberProduct.fst f g),
      φ₂.vcomp (TauCeti.Stack.twoFiberProduct.fst f g)))
    (α₂ : Cell(K, B; φ₁.vcomp (TauCeti.Stack.twoFiberProduct.snd f g),
      φ₂.vcomp (TauCeti.Stack.twoFiberProduct.snd f g))) :
    Cell(K, twoFibreProductStack f g; φ₁, φ₂) := by
  refine Pseudofunctor.StrongTrans.isoMk
    (fun V => Cat.Hom.isoMk (twoFibreProductHomComponent f g α₁ α₂ V)) (fun {V W} v => ?_)
  apply Cat.Hom₂.ext
  ext k
  apply Limits.CategoricalPullback.hom_ext
  · have h : ((α₁.hom.as.app W).toNatTrans.app ((K.toSchPseudofunctor.map v).toFunctor.obj k)) ≫
          (𝟙 _ ≫ ((φ₂.naturality v).hom.toNatTrans.app k).fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) =
        (𝟙 _ ≫ ((φ₁.naturality v).hom.toNatTrans.app k).fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
          (A.toSchPseudofunctor.map v).toFunctor.map ((α₁.hom.as.app V).toNatTrans.app k) :=
      NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans (α₁.hom.as.naturality v)) k
    simp only [Category.id_comp, Category.comp_id] at h
    rw [← twoFibreProductHomComponent_fst f g α₁ α₂ W,
      ← twoFibreProductHomComponent_fst f g α₁ α₂ V] at h
    exact h
  · have h : ((α₂.hom.as.app W).toNatTrans.app ((K.toSchPseudofunctor.map v).toFunctor.obj k)) ≫
          (𝟙 _ ≫ ((φ₂.naturality v).hom.toNatTrans.app k).snd ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) =
        (𝟙 _ ≫ ((φ₁.naturality v).hom.toNatTrans.app k).snd ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
          (B.toSchPseudofunctor.map v).toFunctor.map ((α₂.hom.as.app V).toNatTrans.app k) :=
      NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans (α₂.hom.as.naturality v)) k
    simp only [Category.id_comp, Category.comp_id] at h
    rw [← twoFibreProductHomComponent_snd f g α₁ α₂ W,
      ← twoFibreProductHomComponent_snd f g α₁ α₂ V] at h
    exact h

/-- The invertible modification of `twoFibreProductHomIso` induces the given one on the
first projection. -/
theorem twoFibreProductHomIso_whiskerRight_fst {S : Scheme.{u}} {A B K : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A (schemeStack S))
    (g : StackInGroupoids.Hom B (schemeStack S))
    {φ₁ φ₂ : StackInGroupoids.Hom K (twoFibreProductStack f g)}
    (α₁ : Cell(K, A; φ₁.vcomp (TauCeti.Stack.twoFiberProduct.fst f g),
      φ₂.vcomp (TauCeti.Stack.twoFiberProduct.fst f g)))
    (α₂ : Cell(K, B; φ₁.vcomp (TauCeti.Stack.twoFiberProduct.snd f g),
      φ₂.vcomp (TauCeti.Stack.twoFiberProduct.snd f g))) :
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (twoFibreProductHomIso f g α₁ α₂)
      (TauCeti.Stack.twoFiberProduct.fst f g) = α₁ := by
  apply Iso.ext
  ext V k
  exact twoFibreProductHomComponent_fst f g α₁ α₂ V k

/-- The invertible modification of `twoFibreProductHomIso` induces the given one on the
second projection. -/
theorem twoFibreProductHomIso_whiskerRight_snd {S : Scheme.{u}} {A B K : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A (schemeStack S))
    (g : StackInGroupoids.Hom B (schemeStack S))
    {φ₁ φ₂ : StackInGroupoids.Hom K (twoFibreProductStack f g)}
    (α₁ : Cell(K, A; φ₁.vcomp (TauCeti.Stack.twoFiberProduct.fst f g),
      φ₂.vcomp (TauCeti.Stack.twoFiberProduct.fst f g)))
    (α₂ : Cell(K, B; φ₁.vcomp (TauCeti.Stack.twoFiberProduct.snd f g),
      φ₂.vcomp (TauCeti.Stack.twoFiberProduct.snd f g))) :
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (twoFibreProductHomIso f g α₁ α₂)
      (TauCeti.Stack.twoFiberProduct.snd f g) = α₂ := by
  apply Iso.ext
  ext V k
  exact twoFibreProductHomComponent_snd f g α₁ α₂ V k

/-- `gSq (G := G.X)` is Deligne–Mumford. -/
theorem gSq_isDeligneMumford {S : Scheme.{u}} (G : Grp (Over S)) :
    IsDeligneMumford (gSq (S := S) (G := G.X)) :=
  dmStackFibreProduct_isDeligneMumford (groupToBase (G := G.X)) (groupToBase (G := G.X))
    (schemeStack_isDeligneMumford G.X.left) (schemeStack_isDeligneMumford S)
    (schemeStack_isDeligneMumford G.X.left)

/-- `tripDom (G := G.X) (OnBase X).toBase` is Deligne–Mumford whenever `X` is. -/
theorem tripDom_isDeligneMumford {S : Scheme.{u}} (G : Grp (Over S))
    {X : FppfSliceStack S} (hX : IsDeligneMumford (OnBase X).X) :
    IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase X).toBase) :=
  dmStackFibreProduct_isDeligneMumford (gSqToS (S := S) (G := G.X)) (OnBase X).toBase
    (gSq_isDeligneMumford G) (schemeStack_isDeligneMumford S) hX

/-- The square over `S` that defines `tripActionProductMap`. -/
private def tripActionProductCell {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, schemeStack S;
      (tripFst (S := S) (G := G.X) (OnBase F).toBase).vcomp (gSqToS (S := S) (G := G.X)),
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
        (OnBase F).toBase).vcomp i.left).vcomp (OnBase X).toBase) :=
  bicategoryProductMapCell (B := SchPseudofunctor.{u})
    (P := (tripDom (S := S) (G := G.X) (OnBase F).toBase).toSchPseudofunctor)
    (Q := (gSq (S := S) (G := G.X)).toSchPseudofunctor) (F := (OnBase F).X.toSchPseudofunctor)
    (X := (OnBase X).X.toSchPseudofunctor) (T := (schemeStack S).toSchPseudofunctor)
    (tripFst (S := S) (G := G.X) (OnBase F).toBase) (gSqToS (S := S) (G := G.X))
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X)) (OnBase F).toBase)
    (OnBase F).toBase
    (twoFibreProductComm.{u, u + 1} (gSqToS (S := S) (G := G.X)) (OnBase F).toBase)
    i.left (OnBase X).toBase i.w

/-- The induced map `(G ×_S G) ×_S F ⟶ (G ×_S G) ×_S X` along `i : F ⟶ X`. -/
def tripActionProductMap {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    StackInGroupoids.Hom
      (tripDom (S := S) (G := G.X) (OnBase F).toBase)
      (tripDom (S := S) (G := G.X) (OnBase X).toBase) :=
  twoFibreProductLift.{u, u + 1} (gSqToS (S := S) (G := G.X)) (OnBase X).toBase
    (tripFst (S := S) (G := G.X) (OnBase F).toBase)
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
      (OnBase F).toBase).vcomp i.left)
    (tripActionProductCell G i)

/-- First projection of `tripActionProductMap`: the group elements are kept. -/
def tripActionProductMap_fstIso {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, gSq (S := S) (G := G.X);
      (tripActionProductMap G i).vcomp (tripFst (S := S) (G := G.X) (OnBase X).toBase),
      tripFst (S := S) (G := G.X) (OnBase F).toBase) :=
  twoFibreProductLift_fstIso.{u, u + 1} (gSqToS (S := S) (G := G.X)) (OnBase X).toBase
    (tripFst (S := S) (G := G.X) (OnBase F).toBase)
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
      (OnBase F).toBase).vcomp i.left)
    (tripActionProductCell G i)

/-- Second projection of `tripActionProductMap`: it is `i` on the last factor. -/
def tripActionProductMap_sndIso {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    Cell(tripDom (S := S) (G := G.X) (OnBase F).toBase, (OnBase X).X;
      (tripActionProductMap G i).vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (gSqToS (S := S) (G := G.X)) (OnBase X).toBase),
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
        (OnBase F).toBase).vcomp i.left) :=
  twoFibreProductLift_sndIso.{u, u + 1} (gSqToS (S := S) (G := G.X)) (OnBase X).toBase
    (tripFst (S := S) (G := G.X) (OnBase F).toBase)
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := G.X))
      (OnBase F).toBase).vcomp i.left)
    (tripActionProductCell G i)

/-- The square over `S` that defines `coherentActionWhiskerMap`. -/
private def coherentActionWhiskerCell {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
      (groupSchemeActionProduct G.X (OnBase X)).toBase) :
    Cell(tripDom (S := S) (G := G.X) (OnBase X).toBase, schemeStack S;
      ((tripFst (S := S) (G := G.X) (OnBase X).toBase).vcomp
        (gSqFst (S := S) (G := G.X))).vcomp (groupToBase (S := S) (G := G.X)),
      (((trivialDmStackGroupAction G X).faceDrop).vcomp act).vcomp (OnBase X).toBase) :=
  bicategoryActionWhiskerCell (B := SchPseudofunctor.{u})
    (P := (tripDom (S := S) (G := G.X) (OnBase X).toBase).toSchPseudofunctor)
    (Q := (gSq (S := S) (G := G.X)).toSchPseudofunctor)
    (K := (schemeStack G.X.left).toSchPseudofunctor)
    (L := (groupSchemeActionProduct G.X (OnBase X)).X.toSchPseudofunctor)
    (X := (OnBase X).X.toSchPseudofunctor) (T := (schemeStack S).toSchPseudofunctor)
    (tripFst (S := S) (G := G.X) (OnBase X).toBase)
    (gSqFst (S := S) (G := G.X)) (gSqSnd (S := S) (G := G.X)) (groupToBase (S := S) (G := G.X))
    (twoFibreProductComm.{u, u + 1} (groupToBase (S := S) (G := G.X))
      (groupToBase (S := S) (G := G.X)))
    (trivialDmStackGroupAction G X).faceDrop (actFst (S := S) (G := G.X) (OnBase X).toBase)
    (trivialDmStackGroupAction G X).faceDrop_fst
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) (OnBase X).toBase
    (twoFibreProductComm.{u, u + 1} (groupToBase (S := S) (G := G.X)) (OnBase X).toBase)
    act hOver

/-- The action-whiskered map `bX : (G ×_S G) ×_S X ⟶ G ×_S X`, `(g₁, g₂, x) ↦ (g₁, act(g₂, x))`. -/
def coherentActionWhiskerMap {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
      (groupSchemeActionProduct G.X (OnBase X)).toBase) :
    StackInGroupoids.Hom
      (tripDom (S := S) (G := G.X) (OnBase X).toBase)
      (groupSchemeActionProduct G.X (OnBase X)).X :=
  twoFibreProductLift.{u, u + 1} (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
    ((tripFst (S := S) (G := G.X) (OnBase X).toBase).vcomp (gSqFst (S := S) (G := G.X)))
    (((trivialDmStackGroupAction G X).faceDrop).vcomp act)
    (coherentActionWhiskerCell G act hOver)

/-- Second projection comparison for `coherentActionWhiskerMap`: `bX ≫ prX ≅ rX ≫ act`. -/
def coherentActionWhiskerMap_sndIso {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
      (groupSchemeActionProduct G.X (OnBase X)).toBase) :
    Cell(tripDom (S := S) (G := G.X) (OnBase X).toBase, (OnBase X).X;
      (coherentActionWhiskerMap G act hOver).vcomp
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)),
      ((trivialDmStackGroupAction G X).faceDrop).vcomp act) :=
  twoFibreProductLift_sndIso.{u, u + 1} (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
    ((tripFst (S := S) (G := G.X) (OnBase X).toBase).vcomp (gSqFst (S := S) (G := G.X)))
    (((trivialDmStackGroupAction G X).faceDrop).vcomp act)
    (coherentActionWhiskerCell G act hOver)

/-- First projection comparison for `coherentActionWhiskerMap`: `bX ≫ actFst ≅ tripFst ≫ gSqFst`. -/
def coherentActionWhiskerMap_fstIso {S : Scheme.{u}} (G : Grp (Over S)) {X : FppfSliceStack S}
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
      (groupSchemeActionProduct G.X (OnBase X)).toBase) :
    Cell(tripDom (S := S) (G := G.X) (OnBase X).toBase, schemeStack G.X.left;
      (coherentActionWhiskerMap G act hOver).vcomp
        (actFst (S := S) (G := G.X) (OnBase X).toBase),
      (tripFst (S := S) (G := G.X) (OnBase X).toBase).vcomp (gSqFst (S := S) (G := G.X))) :=
  twoFibreProductLift_fstIso.{u, u + 1} (groupToBase (S := S) (G := G.X)) (OnBase X).toBase
    ((tripFst (S := S) (G := G.X) (OnBase X).toBase).vcomp (gSqFst (S := S) (G := G.X)))
    (((trivialDmStackGroupAction G X).faceDrop).vcomp act)
    (coherentActionWhiskerCell G act hOver)

end HodgeAtoms
