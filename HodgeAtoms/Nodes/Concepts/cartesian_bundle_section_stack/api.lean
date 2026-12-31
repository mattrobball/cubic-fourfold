module

public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Lift a morphism `p : Y ⟶ X` to the section stack `cartesianBundleSectionStack X M`
using a natural section `s` of `M` over `p`. -/
def cartesianBundleSectionStack_lift {Y X : StackInGroupoids.{u}}
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (p : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (s : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map p).obj y)))
    (hs : ∀ {y' y : Y.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      s y' = (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map ((map p).map f).op (s y)) :
    Y.toSchPseudofunctor ⟶ (cartesianBundleSectionStack X M).1.toSchPseudofunctor :=
  totalStackPresheafLift p (M.obj ⋙ CategoryTheory.forget AddCommGrpCat) s hs

/-- Projecting a lifted morphism forgets the section and recovers `p`. -/
theorem cartesianBundleSectionStack_lift_proj {Y X : StackInGroupoids.{u}}
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (p : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (s : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map p).obj y)))
    (hs : ∀ {y' y : Y.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      s y' = (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map ((map p).map f).op (s y)) :
    cartesianBundleSectionStack_lift M p s hs ≫ (cartesianBundleSectionStack X M).2.1 = p :=
  totalStackPresheafLift_proj p (M.obj ⋙ CategoryTheory.forget AddCommGrpCat) s hs

/-- Extract the base object in `X` from a morphism into `cartesianBundleSectionStack X M`. -/
def cartesianBundleSectionStack_base {Y X : StackInGroupoids.{u}}
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (f : Y.toSchPseudofunctor ⟶ (cartesianBundleSectionStack X M).1.toSchPseudofunctor)
    (y : Y.toSchPseudofunctor.CoGrothendieck) :
    X.toSchPseudofunctor.CoGrothendieck :=
  (map (cartesianBundleSectionStack X M).2.1).obj ((map f).obj y)

/-- Extract the section of `M` associated to a morphism into `cartesianBundleSectionStack X M`. -/
def cartesianBundleSectionStack_sec {Y X : StackInGroupoids.{u}}
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (f : Y.toSchPseudofunctor ⟶ (cartesianBundleSectionStack X M).1.toSchPseudofunctor)
    (y : Y.toSchPseudofunctor.CoGrothendieck) :
    (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (op (cartesianBundleSectionStack_base M f y)) :=
  ((map f).obj y).fiber.fiber.down.as

/-- The underlying scheme of `cartesianBundleSectionStack_base M f y` is `y.base`. -/
@[simp]
theorem cartesianBundleSectionStack_base_base {Y X : StackInGroupoids.{u}}
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (f : Y.toSchPseudofunctor ⟶ (cartesianBundleSectionStack X M).1.toSchPseudofunctor)
    (y : Y.toSchPseudofunctor.CoGrothendieck) :
    (cartesianBundleSectionStack_base M f y).base = y.base := by
  rfl

/-- `cartesianBundleSectionStack_base` agrees with `map (f ≫ proj)`. -/
theorem cartesianBundleSectionStack_base_eq {Y X : StackInGroupoids.{u}}
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (f : Y.toSchPseudofunctor ⟶ (cartesianBundleSectionStack X M).1.toSchPseudofunctor)
    (y : Y.toSchPseudofunctor.CoGrothendieck) :
    cartesianBundleSectionStack_base M f y =
      (map (f ≫ (cartesianBundleSectionStack X M).2.1)).obj y := by
  rfl

/-- The section of a lifted morphism equals the section used to build it. -/
theorem cartesianBundleSectionStack_lift_sec {Y X : StackInGroupoids.{u}}
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (p : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (s : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map p).obj y)))
    (hs : ∀ {y' y : Y.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      s y' = (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map ((map p).map f).op (s y))
    (y : Y.toSchPseudofunctor.CoGrothendieck) :
    cartesianBundleSectionStack_sec M (cartesianBundleSectionStack_lift M p s hs) y =
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        (eqToHom ((cartesianBundleSectionStack_base_eq M
            (cartesianBundleSectionStack_lift M p s hs) y).trans
          (congrArg (fun q => (map q).obj y)
            (cartesianBundleSectionStack_lift_proj M p s hs)))).op (s y) := by
  change s y = (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom rfl).op (s y)
  simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Explicit version of `cartesianBundleSectionStack_represents` identifying the
universal section on any morphism into the section stack with `cartesianBundleSectionStack_sec`. -/
theorem cartesianBundleSectionStack_represents_explicit (X : StackInGroupoids.{u})
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u}) :
    let bundle := cartesianBundleSectionStack X M
    let proj := bundle.2.1
    let zero := bundle.2.2
    let F := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
    ∃ univ : ((map proj).op ⋙ F).sections,
      (let projection := (map proj).op
       let comparison : _ ⥤ F.Elements :=
         { obj := fun y => ⟨univ.1 y⟩
           map := fun f => ⟨projection.map f, univ.2 f⟩
           map_id := fun y => Functor.Elements.Hom.ext (projection.map_id y)
           map_comp := fun f g => Functor.Elements.Hom.ext (projection.map_comp f g) }
       comparison.IsEquivalence) ∧
      Pseudofunctor.StrongTrans.vcomp zero proj =
        Pseudofunctor.StrongTrans.id X.toSchPseudofunctor ∧
      (∀ x : X.toSchPseudofunctor.CoGrothendieck,
        univ.1 (op ((map zero).obj x)) =
          (0 : M.obj.obj (op ((map proj).obj ((map zero).obj x))))) ∧
      (∀ {Y : StackInGroupoids.{u}}
        (f : Y.toSchPseudofunctor ⟶ bundle.1.toSchPseudofunctor)
        (y : Y.toSchPseudofunctor.CoGrothendieck),
        univ.1 (op ((map f).obj y)) =
          F.map (eqToHom ((cartesianBundleSectionStack_base_eq M f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f proj))).symm).op
            (cartesianBundleSectionStack_sec M f y)) := by
  let bundle := cartesianBundleSectionStack X M
  let V := bundle.1
  let proj := bundle.2.1
  let F := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  let univ : ((Pseudofunctor.CoGrothendieck.map proj).op ⋙ F).sections :=
    ⟨fun y => y.unop.fiber.fiber.down.as, fun f =>
      (totalStackPresheafMap_natural (CategoryTheory.NatTrans.id F) f.unop).symm⟩
  have hproj_map {a b : V.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ b) :
      (map proj).map f = ⟨f.base, f.fiber.base⟩ := by
    refine Hom.ext _ _ rfl ?_
    change f.fiber.base ≫ 𝟙 _ = f.fiber.base ≫ 𝟙 _
    rfl
  refine ⟨univ, ?_, ?_, fun _ => rfl, fun _ _ => by
    change _ = (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom rfl).op _
    simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl⟩
  · refine { faithful := ?_, full := ?_, essSurj := ?_ }
    · constructor
      intro a b f g h
      have hinj : Function.Injective
          ((map proj).map : (b.unop ⟶ a.unop) →
            ((map proj).obj b.unop ⟶ (map proj).obj a.unop)) := by
        intro f' g' h'
        rw [hproj_map, hproj_map] at h'
        cases f' with
        | mk fbase ffiber =>
          cases g' with
          | mk gbase gfiber =>
            have hbase : fbase = gbase := congrArg Hom.base h'
            cases hbase
            have hfiber : ffiber.base = gfiber.base := by
              exact (Hom.congr h').trans (Category.comp_id _)
            cases ffiber with
            | mk ffbase ffdata =>
              cases gfiber with
              | mk gfbase gfdata =>
                cases hfiber
                refine Hom.ext _ _ rfl ?_
                rw [eqToHom_refl, Category.comp_id]
                exact Hom.ext _ _ rfl Discrete.hom_eq
      apply Quiver.Hom.unop_inj
      apply hinj
      exact Quiver.Hom.op_inj (congrArg (fun φ => φ.hom) h)
    · constructor
      intro a b k
      have hcomp : k.hom.unop =
          (ι X.toSchPseudofunctor b.unop.base).map k.hom.unop.fiber ≫
            cartesianLift a.unop.fiber.base k.hom.unop.base :=
        (ι_map_comp_cartesianLift k.hom.unop.base k.hom.unop.fiber).symm
      let P := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F
      let f : b.unop ⟶ a.unop :=
        { base := k.hom.unop.base
          fiber :=
            { base := k.hom.unop.fiber
              fiber := Discrete.eqToHom k.map_val.symm ≫
                pbEq (P := P) hcomp a.unop.fiber.fiber ≫
                (pbComp (P := P) ((ι X.toSchPseudofunctor b.unop.base).map k.hom.unop.fiber)
                  (cartesianLift a.unop.fiber.base k.hom.unop.base) a.unop.fiber.fiber).hom } }
      refine ⟨f.op, Functor.Elements.Hom.ext ?_⟩
      apply Quiver.Hom.unop_inj
      change (map proj).map f = k.hom.unop
      rw [hproj_map]
      refine Hom.ext _ _ rfl ?_
      change k.hom.unop.fiber = k.hom.unop.fiber ≫ 𝟙 _
      exact (Category.comp_id _).symm
    · constructor
      intro el
      exact ⟨op ⟨el.obj.unop.base, ⟨el.obj.unop.fiber, ULift.up (Discrete.mk el.val)⟩⟩,
        ⟨Iso.refl _⟩⟩
  · exact totalStackPresheafLift_proj (𝟙 X.toSchPseudofunctor) F
      (fun y => (0 : M.obj.obj (op ((map (𝟙 X.toSchPseudofunctor)).obj y))))
      (fun f => (map_zero (M.obj.map ((map (𝟙 X.toSchPseudofunctor)).map f).op).hom).symm)

/-- The total stack of a sheaf of abelian groups represents sections on the big site,
and its zero morphism is a section of the projection and evaluates to zero. -/
theorem cartesianBundleSectionStack_represents (X : StackInGroupoids.{u})
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u}) :
    let bundle := cartesianBundleSectionStack X M
    let proj := bundle.2.1
    let zero := bundle.2.2
    let F := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
    ∃ univ : ((map proj).op ⋙ F).sections,
      (let projection := (map proj).op
       let comparison : _ ⥤ F.Elements :=
         { obj := fun y => ⟨univ.1 y⟩
           map := fun f => ⟨projection.map f, univ.2 f⟩
           map_id := fun y => Functor.Elements.Hom.ext (projection.map_id y)
           map_comp := fun f g => Functor.Elements.Hom.ext (projection.map_comp f g) }
       comparison.IsEquivalence) ∧
      Pseudofunctor.StrongTrans.vcomp zero proj =
        Pseudofunctor.StrongTrans.id X.toSchPseudofunctor ∧
      ∀ x : X.toSchPseudofunctor.CoGrothendieck,
        univ.1 (op ((map zero).obj x)) =
          (0 : M.obj.obj (op ((map proj).obj ((map zero).obj x)))) := by
  obtain ⟨univ, hEquiv, hzp, hz0, _⟩ := cartesianBundleSectionStack_represents_explicit X M
  exact ⟨univ, hEquiv, hzp, hz0⟩

/-- Naturality of `cartesianBundleSectionStack_sec` along any morphism in the big site of `Y`. -/
theorem cartesianBundleSectionStack_sec_natural {Y X : StackInGroupoids.{u}}
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (f : Y.toSchPseudofunctor ⟶ (cartesianBundleSectionStack X M).1.toSchPseudofunctor)
    {y' y : Y.toSchPseudofunctor.CoGrothendieck} (u : y' ⟶ y) :
    cartesianBundleSectionStack_sec M f y' =
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        (eqToHom ((cartesianBundleSectionStack_base_eq M f y').trans
            (congrArg (fun G => G.obj y')
              (Pseudofunctor.CoGrothendieck.map_comp_eq f (cartesianBundleSectionStack X M).2.1))) ≫
          (map (cartesianBundleSectionStack X M).2.1).map ((map f).map u) ≫
          eqToHom ((cartesianBundleSectionStack_base_eq M f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack X M).2.1))).symm).op
        (cartesianBundleSectionStack_sec M f y) := by
  have h := totalStackPresheafMap_natural
    (CategoryTheory.NatTrans.id (M.obj ⋙ CategoryTheory.forget AddCommGrpCat))
    ((map f).map u)
  change ((map f).obj y').fiber.fiber.down.as =
    (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map
      (eqToHom rfl ≫ (map (cartesianBundleSectionStack X M).2.1).map ((map f).map u) ≫
        eqToHom rfl).op
      ((map f).obj y).fiber.fiber.down.as
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h

/-- Restricting the section stack `cartesianBundleSectionStack X M` to the preimage closed
substack `Z` of a closed substack `W` of `X` is strictly isomorphic in `StackInGroupoids`
to the section stack of the pulled-back sheaf `M_W` on `W`, compatibly with the projections. -/
theorem cartesianBundleSectionStack_closedSubstack_iso
    (X : StackInGroupoids.{u})
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (W : ClosedSubstack X)
    (M_W : Sheaf ((Pseudofunctor.CoGrothendieck.forget W.toStack.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (hM : letI : W.objects.IsClosedUnderMapObj := W.isClosedUnderMapObj
      M_W.obj = (map W.objects.ι).op ⋙ M.obj)
    (Z : ClosedSubstack (cartesianBundleSectionStack X M).1)
    (hZ : Z.objects.prop = (inverseImage (cartesianBundleSectionStack X M).2.1 W.objects).prop) :
    letI : W.objects.IsClosedUnderMapObj := W.isClosedUnderMapObj
    letI : Z.objects.IsClosedUnderMapObj := Z.isClosedUnderMapObj
    ∃ e : (cartesianBundleSectionStack W.toStack M_W).1 ≅ Z.toStack,
      (cartesianBundleSectionStack W.toStack M_W).2.1 ≫ W.objects.ι =
        e.hom ≫ Z.objects.ι ≫ (cartesianBundleSectionStack X M).2.1 := by
  let : W.objects.IsClosedUnderMapObj := W.isClosedUnderMapObj
  let : Z.objects.IsClosedUnderMapObj := Z.isClosedUnderMapObj
  cases M_W with | mk objW propW =>
  dsimp only at hM
  subst hM
  let F := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  let F_W := ((map W.objects.ι).op ⋙ M.obj) ⋙ CategoryTheory.forget AddCommGrpCat
  let T := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F
  let T_W := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F_W
  have hmem : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y : (totalStack T).obj b),
      Z.objects.prop b y ↔ W.objects.prop b y.base := fun b y =>
    iff_of_eq (congrFun (congrFun hZ b) y)
  have hmap_ι_eq : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {a₁ a₂ : W.toStack.toSchPseudofunctor.obj b} (f : a₁ ⟶ a₂),
      (map W.objects.ι).map ((ι W.toStack.toSchPseudofunctor b.as.unop).map f) =
        (ι X.toSchPseudofunctor b.as.unop).map f.hom := by
    intro b a₁ a₂ f
    refine Hom.ext _ _ rfl ?_
    change (W.objects.ι.app b).toFunctor.map (f ≫ (W.toStack.toSchPseudofunctor.mapId b).inv.toNatTrans.app a₂) ≫
        (W.objects.ι.naturality (𝟙 b)).hom.toNatTrans.app a₂ =
      (f.hom ≫ (X.toSchPseudofunctor.mapId b).inv.toNatTrans.app a₂.obj) ≫ eqToHom rfl
    change (f.hom ≫ (X.toSchPseudofunctor.mapId b).inv.toNatTrans.app a₂.obj) ≫ 𝟙 _ =
      (f.hom ≫ (X.toSchPseudofunctor.mapId b).inv.toNatTrans.app a₂.obj) ≫ eqToHom rfl
    simp
  have hcart : ∀ {b b' : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (a : W.toStack.toSchPseudofunctor.obj b),
      (map W.objects.ι).map (cartesianLift (F := W.toStack.toSchPseudofunctor) a u.as.unop) =
        cartesianLift (F := X.toSchPseudofunctor) a.obj u.as.unop := by
    intro b b' u a
    refine Hom.ext _ _ rfl ?_
    change (W.objects.ι.app b').toFunctor.map (𝟙 _) ≫
        (W.objects.ι.naturality u).hom.toNatTrans.app a = 𝟙 _ ≫ eqToHom rfl
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ eqToHom rfl
    simp
  let eHomFun (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (totalStack T_W).obj b ⥤ Z.toStack.toSchPseudofunctor.obj b :=
    { obj := fun y => ⟨⟨y.base.obj, y.fiber⟩, (hmem b ⟨y.base.obj, y.fiber⟩).mpr y.base.property⟩
      map := fun {y₁ y₂} f =>
        ObjectProperty.homMk
          { base := f.base.hom
            fiber := Discrete.eqToHom (by
              have hf : y₁.fiber.down.as =
                  F.map ((map W.objects.ι).map ((ι W.toStack.toSchPseudofunctor b.as.unop).map f.base)).op
                    y₂.fiber.down.as := Discrete.eq_of_hom f.fiber
              exact hf.trans (congrArg (fun k => F.map k.op y₂.fiber.down.as) (hmap_ι_eq b f.base))) }
      map_id := fun _ => by
        apply ObjectProperty.hom_ext
        exact Hom.ext _ _ rfl Discrete.hom_eq
      map_comp := fun _ _ => by
        apply ObjectProperty.hom_ext
        exact Hom.ext _ _ rfl Discrete.hom_eq }
  let eInvFun (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      Z.toStack.toSchPseudofunctor.obj b ⥤ (totalStack T_W).obj b :=
    { obj := fun z => ⟨⟨z.obj.base, (hmem b z.obj).mp z.property⟩, z.obj.fiber⟩
      map := fun {z₁ z₂} g =>
        let f : (⟨z₁.obj.base, (hmem b z₁.obj).mp z₁.property⟩ : W.toStack.toSchPseudofunctor.obj b) ⟶
            ⟨z₂.obj.base, (hmem b z₂.obj).mp z₂.property⟩ := ObjectProperty.homMk g.hom.base
        { base := f
          fiber := Discrete.eqToHom (by
            have hg : z₁.obj.fiber.down.as =
                F.map ((ι X.toSchPseudofunctor b.as.unop).map g.hom.base).op
                  z₂.obj.fiber.down.as := Discrete.eq_of_hom g.hom.fiber
            exact hg.trans (congrArg (fun k => F.map k.op z₂.obj.fiber.down.as)
              (hmap_ι_eq b f).symm)) }
      map_id := fun _ => Hom.ext _ _ rfl Discrete.hom_eq
      map_comp := fun _ _ => Hom.ext _ _ rfl Discrete.hom_eq }
  let natHomIso {b b' : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (y : (totalStack T_W).obj b) :
      (eHomFun b').obj (((totalStack T_W).map u).toFunctor.obj y) ≅
        (Z.toStack.toSchPseudofunctor.map u).toFunctor.obj ((eHomFun b).obj y) :=
    { hom := ObjectProperty.homMk
        { base := 𝟙 _
          fiber := Discrete.eqToHom (by
            change F.map ((map W.objects.ι).map (cartesianLift y.base u.as.unop)).op y.fiber.down.as =
              F.map ((ι X.toSchPseudofunctor b'.as.unop).map (𝟙 _)).op
                (F.map (cartesianLift y.base.obj u.as.unop).op y.fiber.down.as)
            erw [(ι X.toSchPseudofunctor b'.as.unop).map_id, op_id, F.map_id, hcart]
            rfl) }
      inv := ObjectProperty.homMk
        { base := 𝟙 _
          fiber := Discrete.eqToHom (by
            change F.map (cartesianLift y.base.obj u.as.unop).op y.fiber.down.as =
              F.map ((ι X.toSchPseudofunctor b'.as.unop).map (𝟙 _)).op
                (F.map ((map W.objects.ι).map (cartesianLift y.base u.as.unop)).op y.fiber.down.as)
            erw [(ι X.toSchPseudofunctor b'.as.unop).map_id, op_id, F.map_id, hcart]
            rfl) }
      hom_inv_id := by
        apply ObjectProperty.hom_ext
        exact Hom.ext _ _ (Category.comp_id _) Discrete.hom_eq
      inv_hom_id := by
        apply ObjectProperty.hom_ext
        exact Hom.ext _ _ (Category.comp_id _) Discrete.hom_eq }
  let natInvIso {b b' : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (z : Z.toStack.toSchPseudofunctor.obj b) :
      (eInvFun b').obj ((Z.toStack.toSchPseudofunctor.map u).toFunctor.obj z) ≅
        ((totalStack T_W).map u).toFunctor.obj ((eInvFun b).obj z) :=
    { hom :=
        { base := 𝟙 _
          fiber := Discrete.eqToHom (by
            change F.map (cartesianLift z.obj.base u.as.unop).op z.obj.fiber.down.as =
              F.map ((map W.objects.ι).map ((ι W.toStack.toSchPseudofunctor b'.as.unop).map (𝟙 _))).op
                (F.map ((map W.objects.ι).map (cartesianLift ((eInvFun b).obj z).base u.as.unop)).op
                  z.obj.fiber.down.as)
            erw [(ι W.toStack.toSchPseudofunctor b'.as.unop).map_id, (map W.objects.ι).map_id,
              op_id, F.map_id, hcart]
            rfl) }
      inv :=
        { base := 𝟙 _
          fiber := Discrete.eqToHom (by
            change F.map ((map W.objects.ι).map (cartesianLift ((eInvFun b).obj z).base u.as.unop)).op
                z.obj.fiber.down.as =
              F.map ((map W.objects.ι).map ((ι W.toStack.toSchPseudofunctor b'.as.unop).map
                (𝟙 (((totalStack T_W).map u).toFunctor.obj ((eInvFun b).obj z)).base))).op
                ((eInvFun b').obj ((Z.toStack.toSchPseudofunctor.map u).toFunctor.obj z)).fiber.down.as
            erw [(ι W.toStack.toSchPseudofunctor b'.as.unop).map_id, (map W.objects.ι).map_id,
              op_id, F.map_id, hcart]
            rfl) }
      hom_inv_id := Hom.ext _ _ (Category.comp_id _) Discrete.hom_eq
      inv_hom_id := Hom.ext _ _ (Category.comp_id _) Discrete.hom_eq }
  let eHom : (cartesianBundleSectionStack W.toStack ⟨(map W.objects.ι).op ⋙ M.obj, propW⟩).1 ⟶
      Z.toStack :=
    { app := fun b => (eHomFun b).toCatHom
      naturality := fun {b b'} u => Cat.Hom.isoMk (NatIso.ofComponents
        (fun y => natHomIso u y)
        (fun {y₁ y₂} f => by
          apply ObjectProperty.hom_ext
          refine Hom.ext _ _ ?_ Discrete.hom_eq
          change (X.toSchPseudofunctor.map u).toFunctor.map f.base.hom ≫ 𝟙 _ =
            𝟙 _ ≫ (X.toSchPseudofunctor.map u).toFunctor.map f.base.hom
          simp))
      naturality_naturality := fun {a b f g} η => by
        obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        apply Cat.Hom₂.ext
        ext y
        apply ObjectProperty.hom_ext
        refine Hom.ext _ _ ?_ Discrete.hom_eq
        change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
        rfl
      naturality_id := fun a => by
        apply Cat.Hom₂.ext
        ext y
        apply ObjectProperty.hom_ext
        refine Hom.ext _ _ ?_ Discrete.hom_eq
        change 𝟙 _ ≫ (X.toSchPseudofunctor.mapId a).hom.toNatTrans.app y.base.obj =
          (X.toSchPseudofunctor.mapId a).hom.toNatTrans.app y.base.obj ≫ 𝟙 _ ≫ 𝟙 _
        simp
      naturality_comp := fun {a b c} f g => by
        apply Cat.Hom₂.ext
        ext y
        apply ObjectProperty.hom_ext
        refine Hom.ext _ _ ?_ Discrete.hom_eq
        change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
          ((Z.toStack.toSchPseudofunctor.map g).toFunctor.map (natHomIso f y).hom).hom.base ≫ 𝟙 _
        have hmap : ((Z.toStack.toSchPseudofunctor.map g).toFunctor.map (natHomIso f y).hom).hom.base = 𝟙 _ :=
          (X.toSchPseudofunctor.map g.as.unop.op.toLoc).toFunctor.map_id _
        rw [hmap]
        repeat (first | erw [Category.id_comp] | erw [Category.comp_id])
        change (totalStackMapCompHom T f.as.unop g.as.unop ((eHomFun a).obj y).obj).base =
          ((totalStackMapCompHom T_W f.as.unop g.as.unop y).base).hom
        erw [totalStackMapCompHom_eq, totalStackMapCompHom_eq]
        rfl }
  let eInv : Z.toStack ⟶
      (cartesianBundleSectionStack W.toStack ⟨(map W.objects.ι).op ⋙ M.obj, propW⟩).1 :=
    { app := fun b => (eInvFun b).toCatHom
      naturality := fun {b b'} u => Cat.Hom.isoMk (NatIso.ofComponents
        (fun z => natInvIso u z)
        (fun {z₁ z₂} g => by
          refine Hom.ext _ _ ?_ Discrete.hom_eq
          apply ObjectProperty.hom_ext
          change (X.toSchPseudofunctor.map u).toFunctor.map g.hom.base ≫ 𝟙 _ =
            𝟙 _ ≫ (X.toSchPseudofunctor.map u).toFunctor.map g.hom.base
          simp))
      naturality_naturality := fun {a b f g} η => by
        obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        apply Cat.Hom₂.ext
        ext z
        refine Hom.ext _ _ ?_ Discrete.hom_eq
        apply ObjectProperty.hom_ext
        change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
        rfl
      naturality_id := fun a => by
        apply Cat.Hom₂.ext
        ext z
        refine Hom.ext _ _ ?_ Discrete.hom_eq
        apply ObjectProperty.hom_ext
        change 𝟙 _ ≫ (X.toSchPseudofunctor.mapId a).hom.toNatTrans.app z.obj.base =
          (X.toSchPseudofunctor.mapId a).hom.toNatTrans.app z.obj.base ≫ 𝟙 _ ≫ 𝟙 _
        simp
      naturality_comp := fun {a b c} f g => by
        apply Cat.Hom₂.ext
        ext z
        refine Hom.ext _ _ ?_ Discrete.hom_eq
        apply ObjectProperty.hom_ext
        change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
          ((((totalStack T_W).map g).toFunctor.map (natInvIso f z).hom).base).hom ≫ 𝟙 _
        have hmap : ((((totalStack T_W).map g).toFunctor.map (natInvIso f z).hom).base).hom = 𝟙 _ :=
          (X.toSchPseudofunctor.map g.as.unop.op.toLoc).toFunctor.map_id _
        rw [hmap]
        repeat (first | erw [Category.id_comp] | erw [Category.comp_id])
        change ((totalStackMapCompHom T_W f.as.unop g.as.unop ((eInvFun a).obj z)).base).hom =
          (totalStackMapCompHom T f.as.unop g.as.unop z.obj).base
        erw [totalStackMapCompHom_eq, totalStackMapCompHom_eq]
        rfl }
  have strongTrans_ext : ∀ {A B : SchPseudofunctor.{u}} {f g : A.StrongTrans B}
      (happ : f.app = g.app)
      (_ : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : a ⟶ b) (x : A.obj a),
        (f.naturality u).hom.toNatTrans.app x =
          eqToHom (by rw [happ]) ≫ (g.naturality u).hom.toNatTrans.app x ≫ eqToHom (by rw [happ])),
      f = g := by
    intro A B f g happ hnat
    cases f with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
    cases g with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
    dsimp only at happ
    subst happ
    congr 1
    funext a b u
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    simpa using hnat u x
  have hhom_inv : eHom ≫ eInv = 𝟙 _ := by
    change eHom.vcomp eInv = Pseudofunctor.StrongTrans.id (totalStack T_W)
    refine strongTrans_ext ?_ ?_
    · funext b
      apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (h_obj := fun y => rfl) (h_map := fun y₁ y₂ f => ?_)
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact Hom.ext _ _ rfl Discrete.hom_eq
    · intro a b u y
      erw [eqToHom_refl, Category.id_comp, Category.comp_id]
      refine Hom.ext _ _ ?_ Discrete.hom_eq
      apply ObjectProperty.hom_ext
      simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
        Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
        Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax,
        Pseudofunctor.StrongTrans.id,
        Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
        Bicategory.whiskerLeftIso_hom, Cat.Hom.toNatTrans_comp,
        Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
        NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
      change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      simp
  have hinv_hom : eInv ≫ eHom = 𝟙 _ := by
    change eInv.vcomp eHom = Pseudofunctor.StrongTrans.id Z.toStack.toSchPseudofunctor
    refine strongTrans_ext ?_ ?_
    · funext b
      apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (h_obj := fun z => rfl) (h_map := fun z₁ z₂ g => ?_)
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      apply ObjectProperty.hom_ext
      exact Hom.ext _ _ rfl Discrete.hom_eq
    · intro a b u z
      erw [eqToHom_refl, Category.id_comp, Category.comp_id]
      apply ObjectProperty.hom_ext
      refine Hom.ext _ _ ?_ Discrete.hom_eq
      simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
        Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
        Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax,
        Pseudofunctor.StrongTrans.id,
        Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
        Bicategory.whiskerLeftIso_hom, Cat.Hom.toNatTrans_comp,
        Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
        NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
      change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      simp
  refine ⟨⟨eHom, eInv, hhom_inv, hinv_hom⟩, ?_⟩
  change (totalStackProj T_W).vcomp W.objects.ι = eHom.vcomp (Z.objects.ι.vcomp (totalStackProj T))
  refine strongTrans_ext ?_ ?_
  · funext b
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (h_obj := fun y => rfl) (h_map := fun y₁ y₂ f => ?_)
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · intro a b u y
    erw [eqToHom_refl, Category.id_comp, Category.comp_id]
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
      Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax,
      Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Cat.Hom.toNatTrans_comp,
      Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp

end HodgeAtoms.Stack
