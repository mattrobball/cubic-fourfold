module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.site_equivalence_is_stack

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms.Stack

universe u v u' v' w a b

/-- A linear Picard stack pulls back along an equivalence of sites, with the pulled-back
presheaf of rings. -/
@[blueprint "linear_picard_site_pullback"]
theorem linearPicard_sitePullback
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (e : C ≌ D) (hJ : e.functor.inducedTopology K = J)
    (O : Sheaf K CommRingCat.{w}) (hO : Presheaf.IsSheaf J (e.functor.op ⋙ O.obj))
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{a, b})
    (L : StructureSheafLinearPicardStack K O P) :
    ∃ L₁ : StructureSheafLinearPicardStack J ⟨e.functor.op ⋙ O.obj, hO⟩
        (e.functor.op.toPseudofunctor.comp P),
      (∀ (T : C) (s : O.obj.obj (op (e.functor.obj T))),
        Nonempty (L₁.scalar T s ≅ L.scalar (e.functor.obj T) s)) ∧
      (Nonempty (∀ (T : C) (s : O.obj.obj (op (e.functor.obj T))),
        L₁.scalar T s = L.scalar (e.functor.obj T) s)) ∧
      (∀ c : C, L₁.monoidal c = L.monoidal (e.functor.obj c)) ∧
      (∀ c : C, HEq (L₁.symmetric c) (L.symmetric (e.functor.obj c))) ∧
      (∀ {c d : LocallyDiscrete Cᵒᵖ} (f : c ⟶ d),
        HEq (L₁.restrictionMonoidal f)
          (L.restrictionMonoidal (e.functor.op.toPseudofunctor.map f))) ∧
      (∀ {c d : C} (f : d ⟶ c) (s : O.obj.obj (op (e.functor.obj c)))
        (x : (e.functor.op.toPseudofunctor.comp P).obj ⟨op c⟩)
        (hscalar : ∀ (T : C) (t : O.obj.obj (op (e.functor.obj T))),
          L₁.scalar T t = L.scalar (e.functor.obj T) t),
        (L₁.scalarRestriction f s).hom.app x =
          eqToHom (congrArg
            (fun F => ((P.map (e.functor.map f).op.toLoc).toFunctor).obj (F.obj x))
            (hscalar c s)) ≫
          (L.scalarRestriction (e.functor.map f) s).hom.app x ≫
          eqToHom (congrArg (fun F => F.obj
            (((P.map (e.functor.map f).op.toLoc).toFunctor).obj x))
            (hscalar d (O.obj.map (e.functor.map f).op s)).symm)) ∧
      (∀ (c : C) (x : (e.functor.op.toPseudofunctor.comp P).obj ⟨op c⟩)
        (hscalar : ∀ (T : C) (t : O.obj.obj (op (e.functor.obj T))),
          L₁.scalar T t = L.scalar (e.functor.obj T) t),
        (L₁.scalarOne c).hom.app x =
          eqToHom (congrArg (fun F => F.obj x) (hscalar c 1)) ≫
          (L.scalarOne (e.functor.obj c)).hom.app x) ∧
      (∀ (c : C) (x : (e.functor.op.toPseudofunctor.comp P).obj ⟨op c⟩)
        (hscalar : ∀ (T : C) (t : O.obj.obj (op (e.functor.obj T))),
          L₁.scalar T t = L.scalar (e.functor.obj T) t)
        (hmono : ∀ c : C, L₁.monoidal c = L.monoidal (e.functor.obj c)),
        (L₁.scalarZero c).hom.app x =
          eqToHom (congrArg (fun F => F.obj x) (hscalar c 0)) ≫
          (L.scalarZero (e.functor.obj c)).hom.app x ≫
          eqToHom (congrArg (fun M => (@MonoidalCategoryStruct.tensorUnit _ _
            (@Monoidal.functorCategoryMonoidalStruct _ _ _ _ M)).obj x)
            (hmono c).symm)) ∧
      (∀ (c : C) (s t : O.obj.obj (op (e.functor.obj c)))
        (x : (e.functor.op.toPseudofunctor.comp P).obj ⟨op c⟩)
        (hscalar : ∀ (T : C) (u : O.obj.obj (op (e.functor.obj T))),
          L₁.scalar T u = L.scalar (e.functor.obj T) u),
        (L₁.scalarMul c s t).hom.app x =
          eqToHom (congrArg (fun F => F.obj x) (hscalar c (s * t))) ≫
          (L.scalarMul (e.functor.obj c) s t).hom.app x ≫
          eqToHom (show ((L.scalar (e.functor.obj c) t ⋙
              L.scalar (e.functor.obj c) s).obj x) =
            ((L.scalar (e.functor.obj c) s).obj
              (((L.scalar (e.functor.obj c) t).obj x)))
            from Functor.comp_obj _ _ _) ≫
          eqToHom (congrArg
            (fun F => F.obj (((L.scalar (e.functor.obj c) t).obj x)))
            (hscalar c s).symm) ≫
          eqToHom (congrArg
            (fun F => ((L₁.scalar c s).obj (F.obj x)))
            (hscalar c t).symm) ≫
          eqToHom (show ((L₁.scalar c s).obj ((L₁.scalar c t).obj x)) =
            ((L₁.scalar c t ⋙ L₁.scalar c s).obj x)
            from (Functor.comp_obj _ _ _).symm)) ∧
      (∀ (c : C) (s : O.obj.obj (op (e.functor.obj c)))
        (hscalar : ∀ (T : C) (t : O.obj.obj (op (e.functor.obj T))),
          L₁.scalar T t = L.scalar (e.functor.obj T) t)
        (hmono : ∀ c : C, L₁.monoidal c = L.monoidal (e.functor.obj c)),
        @Functor.LaxMonoidal.ε _ _ _ _ _ _ (L₁.scalar c s)
          (L₁.scalarMonoidal c s).toLaxMonoidal =
          eqToHom (congrArg (fun M => @MonoidalCategoryStruct.tensorUnit _ _
            M.toMonoidalCategoryStruct) (hmono c)) ≫
          @Functor.LaxMonoidal.ε _ _ _ _ _ _ (L.scalar (e.functor.obj c) s)
            (L.scalarMonoidal (e.functor.obj c) s).toLaxMonoidal ≫
          eqToHom (congrArg (fun M => ((L.scalar (e.functor.obj c) s).obj
            (@MonoidalCategoryStruct.tensorUnit _ _ M.toMonoidalCategoryStruct)))
            (hmono c).symm) ≫
          eqToHom (congrArg (fun F => F.obj
            (@MonoidalCategoryStruct.tensorUnit _ _
              (L₁.monoidal c).toMonoidalCategoryStruct)) (hscalar c s).symm)) := by
  let F := e.functor.op.toPseudofunctor
  letI : ∀ x : LocallyDiscrete Dᵒᵖ, MonoidalCategory (P.obj x) :=
    fun x => L.monoidal (unop x.as)
  letI : ∀ {x y : LocallyDiscrete Dᵒᵖ} (f : x ⟶ y),
      (P.map f).toFunctor.Monoidal := fun {x y} f => L.restrictionMonoidal f
  have hIdArrow (c : LocallyDiscrete Cᵒᵖ) : F.map (𝟙 c) = 𝟙 (F.obj c) := by
    change (e.functor.op.map (𝟙 c.as)).toLoc =
      𝟙 (LocallyDiscrete.mk (e.functor.op.obj c.as))
    simp
  have hMapIdArrow (c : LocallyDiscrete Cᵒᵖ) :
      F.mapId c = eqToIso (hIdArrow c) := by
    apply Iso.ext
    exact Subsingleton.elim _ _
  have hIdMap (c : LocallyDiscrete Cᵒᵖ) :
      P.map (F.map (𝟙 c)) = P.map (𝟙 (F.obj c)) := congrArg P.map (hIdArrow c)
  have hMapId (c : LocallyDiscrete Cᵒᵖ) :
      P.map₂Iso (F.mapId c) = eqToIso (hIdMap c) := by
    rw [hMapIdArrow, CategoryTheory.PrelaxFunctor.map₂Iso_eqToIso]
  have hCompArrow {c d e' : LocallyDiscrete Cᵒᵖ} (f : c ⟶ d) (g : d ⟶ e') :
      F.map (f ≫ g) = F.map f ≫ F.map g := by
    change (e.functor.op.map (f.as ≫ g.as)).toLoc =
      (e.functor.op.map f.as).toLoc ≫ (e.functor.op.map g.as).toLoc
    simp
  have hMapCompArrow {c d e' : LocallyDiscrete Cᵒᵖ} (f : c ⟶ d) (g : d ⟶ e') :
      F.mapComp f g = eqToIso (hCompArrow f g) := by
    apply Iso.ext
    exact Subsingleton.elim _ _
  have hCompMap {c d e' : LocallyDiscrete Cᵒᵖ} (f : c ⟶ d) (g : d ⟶ e') :
      P.map (F.map (f ≫ g)) = P.map (F.map f ≫ F.map g) :=
    congrArg P.map (hCompArrow f g)
  have hMapComp {c d e' : LocallyDiscrete Cᵒᵖ} (f : c ⟶ d) (g : d ⟶ e') :
      P.map₂Iso (F.mapComp f g) = eqToIso (hCompMap f g) := by
    rw [hMapCompArrow, CategoryTheory.PrelaxFunctor.map₂Iso_eqToIso]
  -- Eliminate equality in a fixed Hom type so both functors use the given restriction data.
  have transportMonoidal {X Y : LocallyDiscrete Dᵒᵖ} (p q : X ⟶ Y) (h : p = q) :
      NatTrans.IsMonoidal ((eqToIso (congrArg (fun f : X ⟶ Y => P.map f) h)).hom.toNatTrans) := by
    subst q
    change NatTrans.IsMonoidal (𝟙 (P.map p).toFunctor)
    infer_instance
  refine ⟨{
    groupoid := fun c => L.groupoid (e.functor.obj c)
    isStack := @HodgeAtoms.Stack.isStack_of_siteEquivalence
      C _ D _ J K e hJ P L.isStack
    monoidal := fun c => L.monoidal (e.functor.obj c)
    symmetric := fun c => L.symmetric (e.functor.obj c)
    tensorInvertible := fun c x => L.tensorInvertible (e.functor.obj c) x
    restrictionMonoidal := fun {c d} f =>
      L.restrictionMonoidal (e.functor.op.toPseudofunctor.map f)
    restrictionIdMonoidal := fun c => by
      let X : LocallyDiscrete Cᵒᵖ := ⟨op c⟩
      letI : MonoidalCategory (P.obj (F.obj X)) := L.monoidal (e.functor.obj c)
      letI : (P.map (F.map (𝟙 X))).toFunctor.LaxMonoidal :=
        (L.restrictionMonoidal (F.map (𝟙 X))).toLaxMonoidal
      letI : (P.map (𝟙 (F.obj X))).toFunctor.LaxMonoidal :=
        (L.restrictionMonoidal (𝟙 (F.obj X))).toLaxMonoidal
      letI : (Cat.Hom.toFunctor (𝟙 (P.obj (F.obj X)))).LaxMonoidal :=
        Functor.LaxMonoidal.id
      change NatTrans.IsMonoidal
        ((P.map₂Iso (F.mapId X) ≪≫ P.mapId (F.obj X)).hom.toNatTrans)
      rw [hMapId]
      letI : (P.map (F.map (𝟙 X))).toFunctor.Monoidal :=
        L.restrictionMonoidal (F.map (𝟙 X))
      letI : (P.map (𝟙 (F.obj X))).toFunctor.Monoidal :=
        L.restrictionMonoidal (𝟙 (F.obj X))
      letI : NatTrans.IsMonoidal ((eqToIso (hIdMap X)).hom.toNatTrans) :=
        transportMonoidal _ _ (hIdArrow X)
      letI : NatTrans.IsMonoidal (P.mapId (F.obj X)).hom.toNatTrans :=
        L.restrictionIdMonoidal (e.functor.obj c)
      change NatTrans.IsMonoidal
        (((eqToIso (hIdMap X)).hom.toNatTrans) ≫ (P.mapId (F.obj X)).hom.toNatTrans)
      infer_instance
    restrictionCompMonoidal := fun {c d e₁} f g => by
      let X : LocallyDiscrete Cᵒᵖ := ⟨op c⟩
      let Y : LocallyDiscrete Cᵒᵖ := ⟨op d⟩
      let Z : LocallyDiscrete Cᵒᵖ := ⟨op e₁⟩
      letI : MonoidalCategory (P.obj (F.obj X)) := L.monoidal (e.functor.obj c)
      letI : MonoidalCategory (P.obj (F.obj Y)) := L.monoidal (e.functor.obj d)
      letI : MonoidalCategory (P.obj (F.obj Z)) := L.monoidal (e.functor.obj e₁)
      letI : (P.map (F.map (f.op.toLoc ≫ g.op.toLoc))).toFunctor.LaxMonoidal :=
        (L.restrictionMonoidal (F.map (f.op.toLoc ≫ g.op.toLoc))).toLaxMonoidal
      letI : (P.map (F.map f.op.toLoc)).toFunctor.LaxMonoidal :=
        (L.restrictionMonoidal (F.map f.op.toLoc)).toLaxMonoidal
      letI : (P.map (F.map g.op.toLoc)).toFunctor.LaxMonoidal :=
        (L.restrictionMonoidal (F.map g.op.toLoc)).toLaxMonoidal
      letI : (P.map (F.map f.op.toLoc ≫ F.map g.op.toLoc)).toFunctor.LaxMonoidal :=
        (L.restrictionMonoidal (F.map f.op.toLoc ≫ F.map g.op.toLoc)).toLaxMonoidal
      letI : (P.map (F.map f.op.toLoc) ≫ P.map (F.map g.op.toLoc)).toFunctor.LaxMonoidal :=
        Functor.LaxMonoidal.comp (P.map (F.map f.op.toLoc)).toFunctor
          (P.map (F.map g.op.toLoc)).toFunctor
      change NatTrans.IsMonoidal
        ((P.map₂Iso (F.mapComp f.op.toLoc g.op.toLoc) ≪≫
          P.mapComp (F.map f.op.toLoc) (F.map g.op.toLoc)).hom.toNatTrans)
      rw [hMapComp]
      letI : (P.map (F.map f.op.toLoc)).toFunctor.Monoidal :=
        L.restrictionMonoidal (F.map f.op.toLoc)
      letI : (P.map (F.map g.op.toLoc)).toFunctor.Monoidal :=
        L.restrictionMonoidal (F.map g.op.toLoc)
      letI : NatTrans.IsMonoidal
          (P.mapComp (F.map f.op.toLoc) (F.map g.op.toLoc)).hom.toNatTrans :=
        L.restrictionCompMonoidal (e.functor.map f) (e.functor.map g)
      letI : NatTrans.IsMonoidal
          ((eqToIso (hCompMap f.op.toLoc g.op.toLoc)).hom.toNatTrans) :=
        transportMonoidal _ _ (hCompArrow f.op.toLoc g.op.toLoc)
      change NatTrans.IsMonoidal
        (((eqToIso (hCompMap f.op.toLoc g.op.toLoc)).hom.toNatTrans) ≫
          (P.mapComp (F.map f.op.toLoc) (F.map g.op.toLoc)).hom.toNatTrans)
      infer_instance
    scalar := fun c s => L.scalar (e.functor.obj c) s
    scalarMonoidal := fun c s => L.scalarMonoidal (e.functor.obj c) s
    scalarBraided := fun c s => L.scalarBraided (e.functor.obj c) s
    scalarMul := fun c s t => L.scalarMul (e.functor.obj c) s t
    scalarAdd := fun c s t => L.scalarAdd (e.functor.obj c) s t
    scalarOne := fun c => L.scalarOne (e.functor.obj c)
    scalarZero := fun c => L.scalarZero (e.functor.obj c)
    scalarMulMonoidal := fun c s t => L.scalarMulMonoidal (e.functor.obj c) s t
    scalarOneMonoidal := fun c => L.scalarOneMonoidal (e.functor.obj c)
    scalarAdd_unit := fun c s t => L.scalarAdd_unit (e.functor.obj c) s t
    scalarAdd_tensor := fun c s t x y => L.scalarAdd_tensor (e.functor.obj c) s t x y
    scalarZero_unit := fun c => L.scalarZero_unit (e.functor.obj c)
    scalarZero_tensor := fun c x y => L.scalarZero_tensor (e.functor.obj c) x y
    mul_assoc := fun c s t r x => L.mul_assoc (e.functor.obj c) s t r x
    one_mul := fun c s x => L.one_mul (e.functor.obj c) s x
    mul_one := fun c s x => L.mul_one (e.functor.obj c) s x
    add_assoc := fun c s t r x => L.add_assoc (e.functor.obj c) s t r x
    zero_add := fun c s x => L.zero_add (e.functor.obj c) s x
    add_zero := fun c s x => L.add_zero (e.functor.obj c) s x
    add_comm := fun c s t x => L.add_comm (e.functor.obj c) s t x
    mul_add := fun c s t r x => L.mul_add (e.functor.obj c) s t r x
    add_mul := fun c s t r x => L.add_mul (e.functor.obj c) s t r x
    mul_zero := fun c s x => L.mul_zero (e.functor.obj c) s x
    zero_mul := fun c s x => L.zero_mul (e.functor.obj c) s x
    scalarRestriction := fun f s => L.scalarRestriction (e.functor.map f) s
    scalarRestrictionMonoidal := fun f s =>
      L.scalarRestrictionMonoidal (e.functor.map f) s
    restriction_mul := fun f s t x => L.restriction_mul (e.functor.map f) s t x
    restriction_add := fun f s t x => L.restriction_add (e.functor.map f) s t x
    restriction_one := fun f x => L.restriction_one (e.functor.map f) x
    restriction_zero := fun f x => L.restriction_zero (e.functor.map f) x
    restriction_id := fun c s x => by
      let X : LocallyDiscrete Cᵒᵖ := ⟨op c⟩
      let d := e.functor.obj c
      let comparison := P.map₂Iso (F.mapId X) ≪≫ P.mapId (F.obj X)
      change _ ≫ _ ≫ (L.scalar d s).map (comparison.hom.toNatTrans.app x) =
        comparison.hom.toNatTrans.app ((L.scalar d s).obj x)
      -- Transport the scalar coherence together with its ring-section equality.
      have transport (k : d ⟶ d) (hk : k = 𝟙 d) (hs : O.obj.map k.op s = s) :
          let α := eqToIso (congrArg (fun l : d ⟶ d => P.map l.op.toLoc) hk) ≪≫
            P.mapId ⟨op d⟩
          (L.scalarRestriction k s).hom.app x ≫
              eqToHom (congrArg (fun t => (L.scalar d t).obj
                ((P.map k.op.toLoc).toFunctor.obj x)) hs) ≫
              (L.scalar d s).map (α.hom.toNatTrans.app x) =
            α.hom.toNatTrans.app ((L.scalar d s).obj x) := by
        subst k
        let β := P.mapId ⟨op d⟩
        change _ ≫ _ ≫ (L.scalar d s).map ((Iso.refl _ ≪≫ β).hom.toNatTrans.app x) =
          (Iso.refl _ ≪≫ β).hom.toNatTrans.app ((L.scalar d s).obj x)
        rw [Iso.refl_trans]
        exact L.restriction_id d s x
      dsimp only [comparison]
      rw [hMapId]
      exact transport (e.functor.map (𝟙 c)) (e.functor.map_id c)
        ((e.functor.op ⋙ O.obj).map_id_apply (op c) s)
    restriction_comp := fun {c d e₁} f g s x => by
      let comparison := P.map₂Iso (F.mapComp f.op.toLoc g.op.toLoc) ≪≫
        P.mapComp (F.map f.op.toLoc) (F.map g.op.toLoc)
      change _ ≫ _ ≫ (L.scalar (e.functor.obj e₁) _).map
          (comparison.hom.toNatTrans.app x) =
        comparison.hom.toNatTrans.app ((L.scalar (e.functor.obj c) s).obj x) ≫ _
      have transport (k : e.functor.obj e₁ ⟶ e.functor.obj c)
          (hk : k = e.functor.map g ≫ e.functor.map f)
          (hs : O.obj.map k.op s = O.obj.map (e.functor.map g).op
            (O.obj.map (e.functor.map f).op s)) :
          let α := eqToIso (congrArg
            (fun l : e.functor.obj e₁ ⟶ e.functor.obj c => P.map l.op.toLoc) hk) ≪≫
            P.mapComp (e.functor.map f).op.toLoc (e.functor.map g).op.toLoc
          (L.scalarRestriction k s).hom.app x ≫
              eqToHom (congrArg (fun t => (L.scalar (e.functor.obj e₁) t).obj
                ((P.map k.op.toLoc).toFunctor.obj x)) hs) ≫
              (L.scalar (e.functor.obj e₁)
                (O.obj.map (e.functor.map g).op (O.obj.map (e.functor.map f).op s))).map
                (α.hom.toNatTrans.app x) =
            α.hom.toNatTrans.app ((L.scalar (e.functor.obj c) s).obj x) ≫
              (P.map (e.functor.map g).op.toLoc).toFunctor.map
                ((L.scalarRestriction (e.functor.map f) s).hom.app x) ≫
              (L.scalarRestriction (e.functor.map g)
                (O.obj.map (e.functor.map f).op s)).hom.app
                ((P.map (e.functor.map f).op.toLoc).toFunctor.obj x) := by
        subst k
        let β := P.mapComp (e.functor.map f).op.toLoc (e.functor.map g).op.toLoc
        change _ ≫ _ ≫ (L.scalar (e.functor.obj e₁) _).map
            ((Iso.refl _ ≪≫ β).hom.toNatTrans.app x) =
          (Iso.refl _ ≪≫ β).hom.toNatTrans.app ((L.scalar (e.functor.obj c) s).obj x) ≫ _
        rw [Iso.refl_trans]
        exact L.restriction_comp (e.functor.map f) (e.functor.map g) s x
      dsimp only [comparison]
      rw [hMapComp]
      exact transport (e.functor.map (g ≫ f)) (e.functor.map_comp g f)
        ((e.functor.op ⋙ O.obj).map_comp_apply f.op g.op s)
  }, fun T s => ⟨Iso.refl _⟩, ⟨fun T s => rfl⟩, fun c => rfl,
    fun c => HEq.rfl, fun f => HEq.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro c d f s x hscalar
    rw [show hscalar c s = Eq.refl _ from Subsingleton.elim _ _,
      show hscalar d (O.obj.map (e.functor.map f).op s) = Eq.refl _
        from Subsingleton.elim _ _]
    simp <;> exact rfl
  · intro c x hscalar
    rw [show hscalar c 1 = Eq.refl _ from Subsingleton.elim _ _]
    show (L.scalarOne (e.functor.obj c)).hom.app x =
      𝟙 _ ≫ (L.scalarOne (e.functor.obj c)).hom.app x
    rw [Category.id_comp]
  · intro c x hscalar hmono
    rw [show hscalar c 0 = Eq.refl _ from Subsingleton.elim _ _,
      show hmono c = Eq.refl _ from Subsingleton.elim _ _]
    simp <;> exact rfl
  · intro c s t x hscalar
    rw [show hscalar c (s * t) = Eq.refl _ from Subsingleton.elim _ _,
      show hscalar c s = Eq.refl _ from Subsingleton.elim _ _,
      show hscalar c t = Eq.refl _ from Subsingleton.elim _ _]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change (L.scalarMul (e.functor.obj c) s t).hom.app x =
      (L.scalarMul (e.functor.obj c) s t).hom.app x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  · intro c s hscalar hmono
    rw [show hscalar c s = Eq.refl _ from Subsingleton.elim _ _,
      show hmono c = Eq.refl _ from Subsingleton.elim _ _]
    change @Functor.LaxMonoidal.ε _ _ _ _ _ _ (L.scalar (e.functor.obj c) s)
        (L.scalarMonoidal (e.functor.obj c) s).toLaxMonoidal =
      𝟙 _ ≫ @Functor.LaxMonoidal.ε _ _ _ _ _ _ (L.scalar (e.functor.obj c) s)
        (L.scalarMonoidal (e.functor.obj c) s).toLaxMonoidal ≫ 𝟙 _ ≫ 𝟙 _
    simp

end HodgeAtoms.Stack
