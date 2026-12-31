module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.linear_picard_restrict_scalars
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.linear_picard_site_pullback
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms.Stack

universe u v u' v' w a b

set_option quotPrecheck false in
/-- Transport a structure-sheaf-linear Picard stack along an equivalence of sites
and the specified identification of their rings of sections. -/
@[blueprint "linear_picard_site_equivalence"]
theorem linearPicard_siteEquivalence
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (e : C ≌ D) (_hJ : e.functor.inducedTopology K = J)
    (R : Sheaf J CommRingCat.{w}) (O : Sheaf K CommRingCat.{w})
    (ρ : R.obj ≅ e.functor.op ⋙ O.obj)
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{a, b})
    (L : StructureSheafLinearPicardStack K O P) :
    ∃ L' : StructureSheafLinearPicardStack J R (e.functor.op.toPseudofunctor.comp P),
      (∀ (T : C) (s : R.obj.obj (op T)),
        Nonempty (L'.scalar T s ≅ L.scalar (e.functor.obj T) ((ρ.hom.app (op T)).hom s))) ∧
      (Nonempty (∀ (T : C) (s : R.obj.obj (op T)),
        L'.scalar T s = L.scalar (e.functor.obj T) ((ρ.hom.app (op T)).hom s))) ∧
      (∀ c : C, L'.monoidal c = L.monoidal (e.functor.obj c)) ∧
      (∀ c : C, HEq (L'.symmetric c) (L.symmetric (e.functor.obj c))) ∧
      (∀ {c d : LocallyDiscrete Cᵒᵖ} (f : c ⟶ d),
        HEq (L'.restrictionMonoidal f)
          (L.restrictionMonoidal (e.functor.op.toPseudofunctor.map f))) ∧
      (∀ {c d : C} (f : d ⟶ c) (s : R.obj.obj (op c))
        (x : (e.functor.op.toPseudofunctor.comp P).obj ⟨op c⟩)
        (hρ : O.obj.map (e.functor.map f).op ((ρ.hom.app (op c)).hom s) =
          (ρ.hom.app (op d)).hom (R.obj.map f.op s))
        (hscalar : ∀ (T : C) (t : R.obj.obj (op T)),
          L'.scalar T t = L.scalar (e.functor.obj T) ((ρ.hom.app (op T)).hom t)),
        (L'.scalarRestriction f s).hom.app x ≫
          eqToHom (congrArg
            (fun F => F.obj (((P.map (e.functor.map f).op.toLoc).toFunctor).obj x))
            (hscalar d (R.obj.map f.op s))) =
          eqToHom (congrArg
            (fun F => ((P.map (e.functor.map f).op.toLoc).toFunctor).obj (F.obj x))
            (hscalar c s)) ≫
          (L.scalarRestriction (e.functor.map f) ((ρ.hom.app (op c)).hom s)).hom.app x ≫
          eqToHom (congrArg
            (fun a => ((L.scalar (e.functor.obj d) a).obj
              (((P.map (e.functor.map f).op.toLoc).toFunctor).obj x)))
            hρ)) ∧
      (∀ (c : C) (x : (e.functor.op.toPseudofunctor.comp P).obj ⟨op c⟩)
        (hscalar : ∀ (T : C) (t : R.obj.obj (op T)),
          L'.scalar T t = L.scalar (e.functor.obj T) ((ρ.hom.app (op T)).hom t)),
        (L'.scalarOne c).hom.app x =
          eqToHom (congrArg (fun F => F.obj x) (hscalar c 1)) ≫
          eqToHom (congrArg (fun a => ((L.scalar (e.functor.obj c) a).obj x))
            (map_one (ρ.hom.app (op c)).hom)) ≫
          (L.scalarOne (e.functor.obj c)).hom.app x) ∧
      (∀ (c : C) (x : (e.functor.op.toPseudofunctor.comp P).obj ⟨op c⟩)
        (hscalar : ∀ (T : C) (t : R.obj.obj (op T)),
          L'.scalar T t = L.scalar (e.functor.obj T) ((ρ.hom.app (op T)).hom t))
        (hmono : ∀ c : C, L'.monoidal c = L.monoidal (e.functor.obj c)),
        (L'.scalarZero c).hom.app x =
          eqToHom (congrArg (fun F => F.obj x) (hscalar c 0)) ≫
          eqToHom (congrArg (fun a => ((L.scalar (e.functor.obj c) a).obj x))
            (map_zero (ρ.hom.app (op c)).hom)) ≫
          (L.scalarZero (e.functor.obj c)).hom.app x ≫
          eqToHom (congrArg (fun M => (@MonoidalCategoryStruct.tensorUnit _ _
            (@Monoidal.functorCategoryMonoidalStruct _ _ _ _ M)).obj x)
            (hmono c).symm)) ∧
      (∀ (c : C) (s t : R.obj.obj (op c))
        (x : (e.functor.op.toPseudofunctor.comp P).obj ⟨op c⟩)
        (hscalar : ∀ (T : C) (u : R.obj.obj (op T)),
          L'.scalar T u = L.scalar (e.functor.obj T) ((ρ.hom.app (op T)).hom u)),
        (L'.scalarMul c s t).hom.app x =
          eqToHom (congrArg (fun F => F.obj x) (hscalar c (s * t))) ≫
          eqToHom (congrArg (fun a => ((L.scalar (e.functor.obj c) a).obj x))
            (map_mul (ρ.hom.app (op c)).hom s t)) ≫
          (L.scalarMul (e.functor.obj c) ((ρ.hom.app (op c)).hom s)
            ((ρ.hom.app (op c)).hom t)).hom.app x ≫
          eqToHom (show ((L.scalar (e.functor.obj c) ((ρ.hom.app (op c)).hom t) ⋙
              L.scalar (e.functor.obj c) ((ρ.hom.app (op c)).hom s)).obj x) =
            ((L.scalar (e.functor.obj c) ((ρ.hom.app (op c)).hom s)).obj
              (((L.scalar (e.functor.obj c) ((ρ.hom.app (op c)).hom t)).obj x)))
            from Functor.comp_obj _ _ _) ≫
          eqToHom (congrArg
            (fun F => F.obj
              (((L.scalar (e.functor.obj c) ((ρ.hom.app (op c)).hom t)).obj x)))
            (hscalar c s).symm) ≫
          eqToHom (congrArg
            (fun F => ((L'.scalar c s).obj (F.obj x)))
            (hscalar c t).symm) ≫
          eqToHom (show ((L'.scalar c s).obj ((L'.scalar c t).obj x)) =
            ((L'.scalar c t ⋙ L'.scalar c s).obj x)
            from (Functor.comp_obj _ _ _).symm)) ∧
      (∀ (c : C) (s : R.obj.obj (op c))
        (hscalar : ∀ (T : C) (t : R.obj.obj (op T)),
          L'.scalar T t = L.scalar (e.functor.obj T) ((ρ.hom.app (op T)).hom t))
        (hmono : ∀ c : C, L'.monoidal c = L.monoidal (e.functor.obj c)),
        @Functor.LaxMonoidal.ε _ _ _ _ _ _ (L'.scalar c s)
          (L'.scalarMonoidal c s).toLaxMonoidal =
          eqToHom (congrArg (fun M => @MonoidalCategoryStruct.tensorUnit _ _
            M.toMonoidalCategoryStruct) (hmono c)) ≫
          @Functor.LaxMonoidal.ε _ _ _ _ _ _ (L.scalar (e.functor.obj c)
              ((ρ.hom.app (op c)).hom s))
            (L.scalarMonoidal (e.functor.obj c) ((ρ.hom.app (op c)).hom s)).toLaxMonoidal ≫
          eqToHom (congrArg (fun M => ((L.scalar (e.functor.obj c)
              ((ρ.hom.app (op c)).hom s)).obj
            (@MonoidalCategoryStruct.tensorUnit _ _ M.toMonoidalCategoryStruct)))
            (hmono c).symm) ≫
          eqToHom (congrArg (fun F => F.obj
            (@MonoidalCategoryStruct.tensorUnit _ _
              (L'.monoidal c).toMonoidalCategoryStruct)) (hscalar c s).symm)) := by
  have hO : Presheaf.IsSheaf J (e.functor.op ⋙ O.obj) :=
    (Presheaf.isSheaf_of_iso_iff ρ).1 R.property
  obtain ⟨L₁, h₁nonempty, ⟨h₁scalar⟩, h₁mono, h₁symm, h₁restr, h₁restrC, h₁one,
    h₁zero, h₁mul, h₁eps⟩ := linearPicard_sitePullback e _hJ O hO P L
  obtain ⟨L', h'nonempty, ⟨h'scalar⟩, h'mono, h'symm, h'restr, h'restrC, h'one,
    h'zero, h'mul, h'eps⟩ := linearPicard_restrictScalars R ⟨_, hO⟩ ρ.hom _ L₁
  have hIH : ∀ {C : Type b} [Category.{a, b} C] {X Y : C} (p q : X = Y),
      eqToHom p = eqToHom q := by
    intro C _ X Y p q
    cases p
    cases q
    rfl
  refine ⟨L', fun T s => ⟨(h'nonempty T s).some ≪≫ (h₁nonempty T _).some⟩,
    ⟨fun T s => (h'scalar T s).trans (h₁scalar T _)⟩,
    fun c => (h'mono c).trans (h₁mono c),
    fun c => (h'symm c).trans (h₁symm c), fun f => (h'restr f).trans (h₁restr f),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro c d f s x hρ hscalarG
    have hh : hscalarG =
        (fun T s => (h'scalar T s).trans (h₁scalar T _)) := by
      funext T t
      exact Subsingleton.elim _ _
    rw [hh]
    dsimp only []
    have hsplit :
        eqToHom (congrArg
          (fun F => F.obj (((P.map (e.functor.map f).op.toLoc).toFunctor).obj x))
          ((h'scalar d (R.obj.map f.op s)).trans
            (h₁scalar d ((ρ.hom.app (op d)).hom (R.obj.map f.op s))))) =
          eqToHom (congrArg
            (fun F => F.obj (((P.map (e.functor.map f).op.toLoc).toFunctor).obj x))
            (h'scalar d (R.obj.map f.op s))) ≫
          eqToHom (congrArg
            (fun F => F.obj (((P.map (e.functor.map f).op.toLoc).toFunctor).obj x))
            (h₁scalar d ((ρ.hom.app (op d)).hom (R.obj.map f.op s)))) := by
      rw [← eqToHom_trans]
    erw [hsplit]
    simp only [← Category.assoc]
    change (L'.scalarRestriction f s).hom.app x ≫
      eqToHom (congrArg (fun F => F.obj
        ((((e.functor.op.toPseudofunctor.comp P).map f.op.toLoc).toFunctor).obj x))
        (h'scalar d (R.obj.map f.op s))) ≫
      eqToHom (congrArg (fun F => F.obj
        ((((e.functor.op.toPseudofunctor.comp P).map f.op.toLoc).toFunctor).obj x))
        (h₁scalar d ((ρ.hom.app (op d)).hom (R.obj.map f.op s)))) = _
    rw [← Category.assoc]
    rw [h'restrC f s x hρ h'scalar, h₁restrC f ((ρ.hom.app (op c)).hom s) x h₁scalar]
    repeat erw [← Category.assoc]
    repeat erw [eqToHom_trans]
    repeat erw [Category.assoc]
    repeat erw [eqToHom_trans]
    repeat erw [← Category.assoc]
  · intro c x hscalarG
    have hh : hscalarG =
        (fun T s => (h'scalar T s).trans (h₁scalar T _)) := by
      funext T t
      exact Subsingleton.elim _ _
    rw [hh]
    rw [h'one c x h'scalar, h₁one c x h₁scalar]
    repeat erw [← Category.assoc]
    repeat erw [eqToHom_trans]
    repeat erw [Category.assoc]
    repeat erw [eqToHom_trans]
    repeat erw [← Category.assoc]
    exact rfl
  · intro c x hscalarG hmonoG
    have hh : hscalarG =
        (fun T s => (h'scalar T s).trans (h₁scalar T _)) := by
      funext T t
      exact Subsingleton.elim _ _
    have hh2 : hmonoG =
        (fun c => (h'mono c).trans (h₁mono c)) := by
      funext c
      exact Subsingleton.elim _ _
    rw [hh, hh2]
    rw [h'zero c x h'scalar h'mono, h₁zero c x h₁scalar h₁mono]
    repeat erw [← Category.assoc]
    repeat erw [eqToHom_trans]
    repeat erw [Category.assoc]
    repeat erw [eqToHom_trans]
    repeat erw [← Category.assoc]
  · intro c s t x hscalarG
    have hh : hscalarG =
        (fun T s => (h'scalar T s).trans (h₁scalar T _)) := by
      funext T u
      exact Subsingleton.elim _ _
    rw [hh]
    rw [h'mul c s t x h'scalar,
      h₁mul c ((ρ.hom.app (op c)).hom s) ((ρ.hom.app (op c)).hom t) x h₁scalar]
    repeat erw [← Category.assoc]
    repeat erw [eqToHom_trans]
    repeat erw [Category.assoc]
    repeat erw [eqToHom_trans]
    repeat erw [← Category.assoc]
  · intro c s hscalarG hmonoG
    have hh : hscalarG =
        (fun T s => (h'scalar T s).trans (h₁scalar T _)) := by
      funext T t
      exact Subsingleton.elim _ _
    have hh2 : hmonoG =
        (fun c => (h'mono c).trans (h₁mono c)) := by
      funext c
      exact Subsingleton.elim _ _
    rw [hh, hh2]
    rw [h'eps c s h'scalar h'mono,
      h₁eps c ((ρ.hom.app (op c)).hom s) h₁scalar h₁mono]
    (repeat erw [← Category.assoc] <;> repeat erw [eqToHom_trans] <;>
      repeat erw [Category.assoc] <;> repeat erw [eqToHom_trans] <;>
      repeat erw [← Category.assoc] <;> exact rfl)

end HodgeAtoms.Stack
