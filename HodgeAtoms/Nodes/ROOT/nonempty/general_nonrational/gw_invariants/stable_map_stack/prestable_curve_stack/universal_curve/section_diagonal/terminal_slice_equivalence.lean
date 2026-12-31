module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Equivalence
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullIdApp_hom_val
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.cart_comp_isStronglyCartesian
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

@[expose] public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section AbstractTerminalSlice

variable {C : Type (u + 1)} [Category.{u} C] {Z : C} (hZ : IsTerminal Z)

private noncomputable def mkTerm : C ⥤ Over Z where
  obj T := Over.mk (hZ.from T)
  map f := Over.homMk f (hZ.hom_ext _ _)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private lemma over_terminal_hom_eq {T' T : C}
    (u v : Over.mk (hZ.from T') ⟶ Over.mk (hZ.from T))
    (h : u.left = v.left) : u = v := by
  ext; exact h

/-! ### Step 1: `F ≃ mkTerm.op.toPseudofunctor.comp ((Over.forget Z).op.toPseudofunctor.comp F)` -/

private noncomputable def step1Hom (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}) :
    F ⟶ (mkTerm hZ).op.toPseudofunctor.comp
      ((Over.forget Z).op.toPseudofunctor.comp F) where
  app T := 𝟙 (F.obj T)
  naturality {T T'} u :=
    Cat.Hom.isoMk (NatIso.ofComponents (fun x => Iso.refl _) (fun {_ _} φ => by
      change (F.map u).toFunctor.map φ ≫ 𝟙 _ = 𝟙 _ ≫ (F.map u).toFunctor.map φ
      rw [Category.comp_id, Category.id_comp]))
  naturality_naturality {T T' u v} ξ :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete F
      ((mkTerm hZ).op.toPseudofunctor.comp
        ((Over.forget Z).op.toPseudofunctor.comp F))
      (fun T => 𝟙 (F.obj T))
      (fun {T T'} u => Cat.Hom.isoMk (NatIso.ofComponents (fun x => Iso.refl _) (fun {_ _} φ => by
        change (F.map u).toFunctor.map φ ≫ 𝟙 _ = 𝟙 _ ≫ (F.map u).toFunctor.map φ
        rw [Category.comp_id, Category.id_comp]))) ξ
  naturality_id T := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    change 𝟙 _ ≫ (F.map₂ (𝟙 _) ≫ F.map₂ (𝟙 _) ≫ (F.mapId T).hom).toNatTrans.app x =
      (F.mapId T).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _
    simp
  naturality_comp {T₁ T₂ T₃} u v := by
    cases u; cases v
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    change 𝟙 _ ≫ (F.map₂ (𝟙 _) ≫ F.map₂ (𝟙 _) ≫ (F.mapComp _ _).hom).toNatTrans.app x =
      (F.mapComp _ _).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
        (F.map _).toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp

private theorem step1Equiv (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}) :
    ∃ e : Bicategory.Equivalence F
      ((mkTerm hZ).op.toPseudofunctor.comp
        ((Over.forget Z).op.toPseudofunctor.comp F)), e.hom = step1Hom hZ F := by
  have : ∀ T : LocallyDiscrete Cᵒᵖ, ((step1Hom hZ F).app T).toFunctor.IsEquivalence := fun T => by
    change (𝟭 (F.obj T)).IsEquivalence
    infer_instance
  exact ⟨(step1Hom hZ F).equivalenceOfIsEquivalence,
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom _⟩

/-! ### Step 2: For any `G` on `Over Z`, `mkTerm.op.toPseudofunctor.comp G ≃ sliceExtension G` -/

private lemma coGroth_nat_fiber {𝒮 : Type (u + 1)} [Category.{u} 𝒮]
    (G : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {R S : 𝒮} (f : R ⟶ S) {a b : G.obj ⟨op S⟩} (φ : a ⟶ b) :
    (Pseudofunctor.CoGrothendieck.ι G R).map ((G.map f.op.toLoc).toFunctor.map φ) ≫
      cartesianLift (F := G) b f =
    cartesianLift (F := G) a f ≫
      (Pseudofunctor.CoGrothendieck.ι G S).map φ := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  · change ((G.map f.op.toLoc).toFunctor.map φ ≫
        (G.mapId ⟨op R⟩).inv.toNatTrans.app ((G.map f.op.toLoc).toFunctor.obj b)) ≫
        (G.map (𝟙 R).op.toLoc).toFunctor.map (𝟙 _) ≫
        (G.mapComp f.op.toLoc (𝟙 R).op.toLoc).inv.toNatTrans.app b =
      (𝟙 _ ≫ (G.map f.op.toLoc).toFunctor.map (φ ≫ (G.mapId ⟨op S⟩).inv.toNatTrans.app b) ≫
        (G.mapComp (𝟙 S).op.toLoc f.op.toLoc).inv.toNatTrans.app b) ≫ eqToHom _
    simp [G.mapComp_id_right_inv_app, G.mapComp_id_left_inv_app,
      Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom, ← Cat.Hom₂.comp_app]
    simp [← Functor.map_comp_assoc]
  · exact (Category.id_comp f).trans (Category.comp_id f).symm

private lemma coGroth_comp_fiber {𝒮 : Type (u + 1)} [Category.{u} 𝒮]
    (G : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {R S T : 𝒮} (f : R ⟶ S) (g : S ⟶ T) (b : G.obj ⟨op T⟩) :
    cartesianLift (F := G) b (f ≫ g) =
    (Pseudofunctor.CoGrothendieck.ι G R).map ((G.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app b) ≫
      cartesianLift (F := G) ((G.map g.op.toLoc).toFunctor.obj b) f ≫
      cartesianLift (F := G) b g := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  · change 𝟙 _ = (((G.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app b ≫
        (G.mapId ⟨op R⟩).inv.toNatTrans.app _) ≫
        (G.map (𝟙 R).op.toLoc).toFunctor.map (𝟙 _ ≫
          (G.map f.op.toLoc).toFunctor.map (𝟙 _) ≫
          (G.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app b) ≫
        (G.mapComp (g.op.toLoc ≫ f.op.toLoc) (𝟙 R).op.toLoc).inv.toNatTrans.app b) ≫ eqToHom _
    simp [G.mapComp_id_right_inv_app, Bicategory.Strict.rightUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom]
  · exact (Category.id_comp (f ≫ g)).symm

private lemma coGroth_id_fiber {𝒮 : Type (u + 1)} [Category.{u} 𝒮]
    (G : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {R : 𝒮} (b : G.obj ⟨op R⟩) :
    cartesianLift (F := G) b (𝟙 R) =
      (Pseudofunctor.CoGrothendieck.ι G R).map ((G.mapId ⟨op R⟩).hom.toNatTrans.app b) := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  · change 𝟙 _ = ((G.mapId ⟨op R⟩).hom.toNatTrans.app b ≫
        (G.mapId ⟨op R⟩).inv.toNatTrans.app b) ≫ eqToHom _
    simp
  · rfl

private noncomputable def gApp (G : LocallyDiscrete (Over Z)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (T : Cᵒᵖ) :
    G.obj ⟨op (Over.mk (hZ.from T.unop))⟩ ⥤ (totalProj G).Fiber T.unop where
  obj x := SliceExtension.mk (hZ.from T.unop) x
  map {x y} φ :=
    ⟨(Pseudofunctor.CoGrothendieck.ι G (Over.mk (hZ.from T.unop))).map φ,
      Functor.IsHomLift.map (p := totalProj G)
        ((Pseudofunctor.CoGrothendieck.ι G (Over.mk (hZ.from T.unop))).map φ)⟩
  map_id x := by
    apply SliceExtension.hom_ext
    exact (Pseudofunctor.CoGrothendieck.ι G (Over.mk (hZ.from T.unop))).map_id x
  map_comp φ ψ := by
    apply SliceExtension.hom_ext
    exact (Pseudofunctor.CoGrothendieck.ι G (Over.mk (hZ.from T.unop))).map_comp φ ψ

private noncomputable def gCartLift (G : LocallyDiscrete (Over Z)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {T T' : C} (h : T' ⟶ T) (a : (totalProj G).Fiber T) :
    ((SliceExtension.pull h).obj a).1 ⟶ a.1 :=
  let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
  let x : G.obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
  let d := domainCartesianLift x f
  (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta a))
    (cartesianLift x f) : d ⟶ Subtype.val a)

private lemma gObj_eq_gen (G : LocallyDiscrete (Over Z)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {T T' : C} (u : T' ⟶ T) (g : T ⟶ Z) (g' : T' ⟶ Z) (hg : g' = u ≫ g)
    (x : G.obj ⟨op (Over.mk g)⟩) :
    SliceExtension.mk (F := G) g'
        ((G.map (Over.homMk u hg.symm : Over.mk g' ⟶ Over.mk g).op.toLoc).toFunctor.obj x) =
      (SliceExtension.pull (F := G) u).obj (SliceExtension.mk (F := G) g x) := by
  subst hg; rfl

private lemma gObj_eq (G : LocallyDiscrete (Over Z)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {T T' : Cᵒᵖ} (u : T ⟶ T') (x : G.obj ⟨op (Over.mk (hZ.from T.unop))⟩) :
    (gApp hZ G T').obj ((G.map ((mkTerm hZ).map u.unop).op.toLoc).toFunctor.obj x) =
      (SliceExtension.pull u.unop).obj ((gApp hZ G T).obj x) :=
  gObj_eq_gen G u.unop (hZ.from T.unop) (hZ.from T'.unop) (hZ.hom_ext _ _) x

private lemma gCart_eq_gen (G : LocallyDiscrete (Over Z)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {T T' : C} (u : T' ⟶ T) (g : T ⟶ Z) (g' : T' ⟶ Z) (hg : g' = u ≫ g)
    (x : G.obj ⟨op (Over.mk g)⟩) :
    (eqToHom (gObj_eq_gen G u g g' hg x)).1 ≫
        gCartLift G u (SliceExtension.mk (F := G) g x) =
      cartesianLift (F := G) x (Over.homMk u hg.symm : Over.mk g' ⟶ Over.mk g) := by
  subst hg
  dsimp only [gCartLift, SliceExtension.eqToHom_val, eqToHom_refl, Eq.mp]
  exact Category.id_comp _

private lemma gCart_eq (G : LocallyDiscrete (Over Z)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {T T' : Cᵒᵖ} (u : T ⟶ T') (x : G.obj ⟨op (Over.mk (hZ.from T.unop))⟩) :
    (eqToHom (gObj_eq hZ G u x)).1 ≫ gCartLift G u.unop ((gApp hZ G T).obj x) =
      cartesianLift (F := G) x ((mkTerm hZ).map u.unop) :=
  gCart_eq_gen G u.unop (hZ.from T.unop) (hZ.from T'.unop) (hZ.hom_ext _ _) x

private lemma gNat_aux (G : LocallyDiscrete (Over Z)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {T T' : LocallyDiscrete Cᵒᵖ} (u : T ⟶ T')
    {x y : G.obj ⟨op (Over.mk (hZ.from T.as.unop))⟩} (φ : x ⟶ y) :
    (gApp hZ G T'.as).map ((G.map ((mkTerm hZ).map u.as.unop).op.toLoc).toFunctor.map φ) ≫
        eqToHom (gObj_eq hZ G u.as y) =
      eqToHom (gObj_eq hZ G u.as x) ≫ (SliceExtension.pull u.as.unop).map ((gApp hZ G T.as).map φ) := by
  have : (totalProj G).IsStronglyCartesian u.as.unop
      (gCartLift G u.as.unop ((gApp hZ G T.as).obj y)) :=
    SliceExtension.cart_isStronglyCartesian _ _
  refine SliceExtension.ext_of_cart u.as.unop (gCartLift G u.as.unop ((gApp hZ G T.as).obj y)) ?_
  have hpf : ((SliceExtension.pull u.as.unop).map ((gApp hZ G T.as).map φ)).1 ≫
        gCartLift G u.as.unop ((gApp hZ G T.as).obj y) =
      gCartLift G u.as.unop ((gApp hZ G T.as).obj x) ≫ ((gApp hZ G T.as).map φ).1 :=
    SliceExtension.pullMap_fac u.as.unop ((gApp hZ G T.as).map φ)
  let ψf := ((gApp hZ G T'.as).map
    ((G.map ((mkTerm hZ).map u.as.unop).op.toLoc).toFunctor.map φ)).1
  change (ψf ≫ (eqToHom (gObj_eq hZ G u.as y)).1) ≫
      gCartLift G u.as.unop ((gApp hZ G T.as).obj y) =
    ((eqToHom (gObj_eq hZ G u.as x)).1 ≫ ((SliceExtension.pull u.as.unop).map ((gApp hZ G T.as).map φ)).1) ≫
      gCartLift G u.as.unop ((gApp hZ G T.as).obj y)
  have h1 := (Category.assoc ψf (eqToHom (gObj_eq hZ G u.as y)).1
      (gCartLift G u.as.unop ((gApp hZ G T.as).obj y))).trans
    (congrArg (ψf ≫ ·) (gCart_eq hZ G u.as y))
  have h2 := coGroth_nat_fiber G ((mkTerm hZ).map u.as.unop) φ
  have h3 := (congrArg (· ≫ ((gApp hZ G T.as).map φ).1) (gCart_eq hZ G u.as x).symm).trans
    ((Category.assoc (eqToHom (gObj_eq hZ G u.as x)).1 _ _).trans
      ((congrArg ((eqToHom (gObj_eq hZ G u.as x)).1 ≫ ·) hpf.symm).trans
        (Category.assoc _ _ _).symm))
  exact h1.trans (h2.trans h3)

private lemma gNatComp_aux (G : LocallyDiscrete (Over Z)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {T₁ T₂ T₃ : LocallyDiscrete Cᵒᵖ} (u : T₁ ⟶ T₂) (v : T₂ ⟶ T₃)
    (x : G.obj ⟨op (Over.mk (hZ.from T₁.as.unop))⟩) :
    let G₀ := (mkTerm hZ).op.toPseudofunctor.comp G
    eqToHom (gObj_eq hZ G (u.as ≫ v.as) x) ≫
        (SliceExtension.pullComp u.as.unop v.as.unop).hom.app ((gApp hZ G T₁.as).obj x) =
      (gApp hZ G T₃.as).map ((G₀.mapComp u v).hom.toNatTrans.app x) ≫
        eqToHom (gObj_eq hZ G v.as ((G.map ((mkTerm hZ).map u.as.unop).op.toLoc).toFunctor.obj x)) ≫
        (SliceExtension.pull v.as.unop).map (eqToHom (gObj_eq hZ G u.as x)) := by
  let G₀ := (mkTerm hZ).op.toPseudofunctor.comp G
  let u' := (mkTerm hZ).map u.as.unop
  let v' := (mkTerm hZ).map v.as.unop
  let cv₁ := gCartLift G v.as.unop ((SliceExtension.pull u.as.unop).obj ((gApp hZ G T₁.as).obj x))
  let cu := gCartLift G u.as.unop ((gApp hZ G T₁.as).obj x)
  let ψ := cv₁ ≫ cu
  have : (totalProj G).IsStronglyCartesian (v.as.unop ≫ u.as.unop) ψ :=
    SliceExtension.cart_comp_isStronglyCartesian u.as.unop v.as.unop ((gApp hZ G T₁.as).obj x)
  refine SliceExtension.ext_of_cart (v.as.unop ≫ u.as.unop) ψ ?_
  have hcomp_fac : ((SliceExtension.pullComp u.as.unop v.as.unop).hom.app ((gApp hZ G T₁.as).obj x)).1 ≫ ψ =
      gCartLift G (v.as.unop ≫ u.as.unop) ((gApp hZ G T₁.as).obj x) :=
    SliceExtension.pullComp_hom_fac u.as.unop v.as.unop ((gApp hZ G T₁.as).obj x)
  have hrhs1 : ((SliceExtension.pull v.as.unop).map (eqToHom (gObj_eq hZ G u.as x))).1 ≫ cv₁ =
      gCartLift G v.as.unop ((gApp hZ G T₂.as).obj ((G.map u'.op.toLoc).toFunctor.obj x)) ≫
      (eqToHom (gObj_eq hZ G u.as x)).1 :=
    SliceExtension.pullMap_fac v.as.unop (eqToHom (gObj_eq hZ G u.as x))
  have hlhs : ((eqToHom (gObj_eq hZ G (u.as ≫ v.as) x)).1 ≫
        ((SliceExtension.pullComp u.as.unop v.as.unop).hom.app ((gApp hZ G T₁.as).obj x)).1) ≫ ψ =
      cartesianLift (F := G) x (v' ≫ u') := by
    rw [Category.assoc, hcomp_fac]
    exact gCart_eq hZ G (u.as ≫ v.as) x
  have hmapComp : (G₀.mapComp u v).hom.toNatTrans.app x =
      (G.mapComp u'.op.toLoc v'.op.toLoc).hom.toNatTrans.app x := by
    dsimp only [G₀]
    change (G.map₂ (𝟙 (u'.op.toLoc ≫ v'.op.toLoc))).toNatTrans.app x ≫
        (G.mapComp u'.op.toLoc v'.op.toLoc).hom.toNatTrans.app x =
      (G.mapComp u'.op.toLoc v'.op.toLoc).hom.toNatTrans.app x
    rw [G.map₂_id]
    exact Category.id_comp _
  let α := ((gApp hZ G T₃.as).map ((G.mapComp u'.op.toLoc v'.op.toLoc).hom.toNatTrans.app x)).1
  let β := (eqToHom (gObj_eq hZ G v.as ((G.map u'.op.toLoc).toFunctor.obj x))).1
  let γ := ((SliceExtension.pull v.as.unop).map (eqToHom (gObj_eq hZ G u.as x))).1
  let cv₂ := gCartLift G v.as.unop ((gApp hZ G T₂.as).obj ((G.map u'.op.toLoc).toFunctor.obj x))
  let δ := (eqToHom (gObj_eq hZ G u.as x)).1
  have h1 : (α ≫ β ≫ γ) ≫ ψ = α ≫ β ≫ (γ ≫ cv₁) ≫ cu :=
    (Category.assoc α (β ≫ γ) (cv₁ ≫ cu)).trans
      (congrArg (α ≫ ·)
        ((Category.assoc β γ (cv₁ ≫ cu)).trans
          (congrArg (β ≫ ·) (Category.assoc γ cv₁ cu).symm)))
  have h2 : α ≫ β ≫ (γ ≫ cv₁) ≫ cu = α ≫ β ≫ (cv₂ ≫ δ) ≫ cu :=
    congrArg (α ≫ β ≫ · ≫ cu) hrhs1
  have h3 : α ≫ β ≫ (cv₂ ≫ δ) ≫ cu = α ≫ (β ≫ cv₂) ≫ (δ ≫ cu) :=
    congrArg (α ≫ ·)
      ((congrArg (β ≫ ·) (Category.assoc cv₂ δ cu)).trans
        (Category.assoc β cv₂ (δ ≫ cu)).symm)
  have h4 : α ≫ (β ≫ cv₂) ≫ (δ ≫ cu) =
      α ≫ cartesianLift (F := G) ((G.map u'.op.toLoc).toFunctor.obj x) v' ≫
        cartesianLift (F := G) x u' :=
    congrArg (α ≫ ·)
      (congrArg₂ (· ≫ ·)
        (gCart_eq hZ G v.as ((G.map u'.op.toLoc).toFunctor.obj x))
        (gCart_eq hZ G u.as x))
  change ((eqToHom (gObj_eq hZ G (u.as ≫ v.as) x)).1 ≫
      ((SliceExtension.pullComp u.as.unop v.as.unop).hom.app ((gApp hZ G T₁.as).obj x)).1) ≫ ψ =
    (((gApp hZ G T₃.as).map ((G₀.mapComp u v).hom.toNatTrans.app x)).1 ≫ β ≫ γ) ≫ ψ
  rw [hmapComp, hlhs]
  exact (coGroth_comp_fiber G v' u' x).trans (h1.trans (h2.trans (h3.trans h4))).symm

private lemma cat_nat_comp_eq {A B C A' B' C' : Cat.{u, u + 1}}
    {F₁ : A ⟶ B} {F₂ : B ⟶ C} {F₁₂ : A ⟶ C}
    {G₁ : A' ⟶ B'} {G₂ : B' ⟶ C'} {G₁₂ : A' ⟶ C'}
    {ηA : A ⟶ A'} {ηB : B ⟶ B'} {ηC : C ⟶ C'}
    (n₁ : F₁ ≫ ηB ⟶ ηA ≫ G₁) (n₂ : F₂ ≫ ηC ⟶ ηB ≫ G₂) (n₁₂ : F₁₂ ≫ ηC ⟶ ηA ≫ G₁₂)
    (mF : F₁₂ ⟶ F₁ ≫ F₂) (mG : G₁₂ ⟶ G₁ ≫ G₂)
    (h : ∀ x, n₁₂.toNatTrans.app x ≫ mG.toNatTrans.app (ηA.toFunctor.obj x) =
      ηC.toFunctor.map (mF.toNatTrans.app x) ≫
        n₂.toNatTrans.app (F₁.toFunctor.obj x) ≫
        G₂.toFunctor.map (n₁.toNatTrans.app x)) :
    n₁₂ ≫ ηA ◁ mG =
      mF ▷ ηC ≫ (α_ F₁ F₂ ηC).hom ≫ F₁ ◁ n₂ ≫ (α_ F₁ ηB G₂).inv ≫
        n₁ ▷ G₂ ≫ (α_ ηA G₁ G₂).hom := by
  ext x
  simpa using h x

private noncomputable def step2Hom (G : LocallyDiscrete (Over Z)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) :
    (mkTerm hZ).op.toPseudofunctor.comp G ⟶ sliceExtension G where
  app T := (gApp hZ G T.as).toCatHom
  naturality {T T'} u := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => eqToIso (gObj_eq hZ G u.as x))
    (fun {x y} φ => gNat_aux hZ G u φ))
  naturality_naturality {T T' u v} ξ :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete
      ((mkTerm hZ).op.toPseudofunctor.comp G) (sliceExtension G)
      (fun T => (gApp hZ G T.as).toCatHom)
      (fun {T T'} u => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (gObj_eq hZ G u.as x))
        (fun {x y} φ => gNat_aux hZ G u φ))) ξ
  naturality_id T := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun x => ?_))
    let G₀ := (mkTerm hZ).op.toPseudofunctor.comp G
    change eqToHom (gObj_eq hZ G (𝟙 T.as) x) ≫
        (SliceExtension.pullIdApp ((gApp hZ G T.as).obj x)).hom =
      (gApp hZ G T.as).map ((G₀.mapId T).hom.toNatTrans.app x) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    apply SliceExtension.hom_ext
    have hmapId : (G₀.mapId T).hom.toNatTrans.app x =
        (G.mapId ⟨op (Over.mk (hZ.from T.as.unop))⟩).hom.toNatTrans.app x := by
      dsimp only [G₀]
      change (G.map₂ (𝟙 _)).toNatTrans.app x ≫
          (G.mapId ⟨op (Over.mk (hZ.from T.as.unop))⟩).hom.toNatTrans.app x =
        (G.mapId ⟨op (Over.mk (hZ.from T.as.unop))⟩).hom.toNatTrans.app x
      erw [G.map₂_id, Cat.Hom₂.id_app, Category.id_comp]
    change (eqToHom (gObj_eq hZ G (𝟙 T.as) x)).1 ≫
        (SliceExtension.pullIdApp ((gApp hZ G T.as).obj x)).hom.1 =
      ((gApp hZ G T.as).map ((G₀.mapId T).hom.toNatTrans.app x)).1
    rw [SliceExtension.pullIdApp_hom_val, hmapId]
    exact (gCart_eq hZ G (𝟙 T.as) x).trans (coGroth_id_fiber G x)
  naturality_comp {T₁ T₂ T₃} u v :=
    cat_nat_comp_eq _ _ _ _ _ (gNatComp_aux hZ G u v)

private theorem step2Equiv (G : LocallyDiscrete (Over Z)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) :
    ∃ e : Bicategory.Equivalence
      ((mkTerm hZ).op.toPseudofunctor.comp G) (sliceExtension G), e.hom = step2Hom hZ G := by
  let η := step2Hom hZ G
  have : ∀ T : LocallyDiscrete Cᵒᵖ, (η.app T).toFunctor.IsEquivalence := by
    intro T
    have : (η.app T).toFunctor.Full := ⟨fun {x y} φ => by
      have : (totalProj G).IsHomLift (𝟙 T.as.unop) φ.1 := φ.2
      have hbase : φ.1.base = 𝟙 (Over.mk (hZ.from T.as.unop)) := by
        apply over_terminal_hom_eq
        have h := IsHomLift.fac' (totalProj G) (𝟙 T.as.unop) φ.1
        exact h.trans (by change eqToHom rfl ≫ 𝟙 _ ≫ eqToHom rfl = 𝟙 _; simp)
      rcases φ with ⟨⟨fb, ff⟩, hφ⟩
      dsimp only at hbase
      subst hbase
      refine ⟨ff ≫ (G.mapId ⟨op (Over.mk (hZ.from T.as.unop))⟩).hom.toNatTrans.app y, ?_⟩
      apply SliceExtension.hom_ext
      apply Pseudofunctor.CoGrothendieck.Hom.ext
      · dsimp [η, step2Hom, gApp, Pseudofunctor.CoGrothendieck.ι]
        exact (Category.assoc _ _ _).trans (by
          erw [Cat.Hom.hom_inv_id_toNatTrans_app, eqToHom_refl]; rfl)
      · rfl⟩
    have : (η.app T).toFunctor.Faithful := ⟨fun {x y} φ₁ φ₂ h => by
      have hval : ((gApp hZ G T.as).map φ₁).1 = ((gApp hZ G T.as).map φ₂).1 := congrArg Subtype.val h
      obtain ⟨_, hfib⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1 hval
      dsimp [gApp, Pseudofunctor.CoGrothendieck.ι] at hfib
      erw [eqToHom_refl, Category.comp_id] at hfib
      have : IsIso ((G.mapId ⟨op (Over.mk (hZ.from T.as.unop))⟩).inv.toNatTrans.app y) :=
        ⟨(G.mapId ⟨op (Over.mk (hZ.from T.as.unop))⟩).hom.toNatTrans.app y,
          Cat.Hom.inv_hom_id_toNatTrans_app _ _, Cat.Hom.hom_inv_id_toNatTrans_app _ _⟩
      exact (cancel_mono ((G.mapId ⟨op (Over.mk (hZ.from T.as.unop))⟩).inv.toNatTrans.app y)).1
        hfib⟩
    have : (η.app T).toFunctor.EssSurj := ⟨fun a => by
      have hg : SliceExtension.g a = hZ.from T.as.unop := hZ.hom_ext _ _
      let x' : G.obj ⟨op (Over.mk (hZ.from T.as.unop))⟩ :=
        hg ▸ ((SliceExtension.base_eq a).symm ▸ a.1.fiber)
      exact ⟨x', ⟨eqToIso (SliceExtension.mk_eta' a hg)⟩⟩⟩
    exact {}
  exact ⟨η.equivalenceOfIsEquivalence,
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom _⟩

end AbstractTerminalSlice

/-- For a terminal scheme `Z`, the slice extension of the restriction of a category-valued
pseudofunctor to schemes over `Z` is equivalent to the original pseudofunctor, by an equivalence
sending an object `x` over `T` to `x` placed over the unique morphism `T ⟶ Z`. -/
@[blueprint "marked_curve_stack_terminal_slice_equivalence_at"]
theorem schPseudofunctor_terminalSliceEquivalenceAt {Z : Scheme.{u}} (hZ : IsTerminal Z)
    (F : SchPseudofunctor.{u})
    (hG : ∀ T : (Over Z)ᵒᵖ,
      IsGroupoid (((Over.forget Z).op.toPseudofunctor.comp F).obj ⟨T⟩))
    (hS : ((Over.forget Z).op.toPseudofunctor.comp F).IsStack
      (Scheme.fppfTopology.over Z)) :
    ∃ e : Bicategory.Equivalence F
      (StackOver.ofSlice ((Over.forget Z).op.toPseudofunctor.comp F) hG hS).X.toSchPseudofunctor,
      ∀ (T : Scheme.{u}) (x : F.obj ⟨op T⟩),
        (e.hom.app ⟨op T⟩).toFunctor.obj x =
          SliceExtension.mk (F := (Over.forget Z).op.toPseudofunctor.comp F) (hZ.from T) x := by
  obtain ⟨e1, h1⟩ := step1Equiv hZ F
  obtain ⟨e2, h2⟩ := step2Equiv hZ ((Over.forget Z).op.toPseudofunctor.comp F)
  have h : (e1.trans e2).hom = step1Hom hZ F ≫
      step2Hom hZ ((Over.forget Z).op.toPseudofunctor.comp F) := by
    rw [Bicategory.Equivalence.trans_hom, h1, h2]
  have hx : ∀ (T : Scheme.{u}) (x : F.obj ⟨op T⟩),
      ((e1.trans e2).hom.app ⟨op T⟩).toFunctor.obj x =
        SliceExtension.mk (F := (Over.forget Z).op.toPseudofunctor.comp F) (hZ.from T) x := by
    intro T x
    rw [h]
    rfl
  exact ⟨e1.trans e2, hx⟩

/-- For a category-valued pseudofunctor on schemes, the slice extension of its restriction to the
terminal scheme is equivalent to the original pseudofunctor. -/
@[blueprint "marked_curve_stack_terminal_slice_equivalence"]
theorem schPseudofunctor_terminalSliceEquivalence (F : SchPseudofunctor.{u})
    (hG : ∀ T : (Over (⊤_ Scheme.{u}))ᵒᵖ,
      IsGroupoid (((Over.forget (⊤_ Scheme.{u})).op.toPseudofunctor.comp F).obj ⟨T⟩))
    (hS : ((Over.forget (⊤_ Scheme.{u})).op.toPseudofunctor.comp F).IsStack
      (Scheme.fppfTopology.over (⊤_ Scheme.{u}))) :
    Nonempty (Bicategory.Equivalence F
      (StackOver.ofSlice
        ((Over.forget (⊤_ Scheme.{u})).op.toPseudofunctor.comp F)
        hG hS).X.toSchPseudofunctor) := by
  obtain ⟨e, -⟩ := schPseudofunctor_terminalSliceEquivalenceAt terminalIsTerminal F hG hS
  exact ⟨e⟩

end HodgeAtoms.Stack
