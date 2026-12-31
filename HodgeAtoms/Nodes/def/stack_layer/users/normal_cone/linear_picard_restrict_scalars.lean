module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms.Stack

universe u v u' v' w a b

/-- A linear Picard structure restricts along a morphism of presheaves of commutative rings. -/
@[blueprint "linear_picard_restrict_scalars"]
theorem linearPicard_restrictScalars
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (R O : Sheaf J CommRingCat.{w}) (φ : R.obj ⟶ O.obj)
    (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{a, b})
    (L : StructureSheafLinearPicardStack J O P) :
    ∃ L' : StructureSheafLinearPicardStack J R P,
      (∀ (T : C) (s : R.obj.obj (op T)),
        Nonempty (L'.scalar T s ≅ L.scalar T ((φ.app (op T)).hom s))) ∧
      (Nonempty (∀ (T : C) (s : R.obj.obj (op T)),
        L'.scalar T s = L.scalar T ((φ.app (op T)).hom s))) ∧
      (∀ c : C, L'.monoidal c = L.monoidal c) ∧
      (∀ c : C, HEq (L'.symmetric c) (L.symmetric c)) ∧
      (∀ {c d : LocallyDiscrete Cᵒᵖ} (f : c ⟶ d),
        HEq (L'.restrictionMonoidal f) (L.restrictionMonoidal f)) ∧
      (∀ {c d : C} (f : d ⟶ c) (s : R.obj.obj (op c))
        (x : P.obj ⟨op c⟩)
        (hφ : O.obj.map f.op ((φ.app (op c)).hom s) =
          (φ.app (op d)).hom (R.obj.map f.op s))
        (hscalar : ∀ (T : C) (t : R.obj.obj (op T)),
          L'.scalar T t = L.scalar T ((φ.app (op T)).hom t)),
        (L'.scalarRestriction f s).hom.app x ≫
          eqToHom (congrArg
            (fun F => F.obj (((P.map f.op.toLoc).toFunctor).obj x))
            (hscalar d (R.obj.map f.op s))) =
          eqToHom (congrArg
            (fun F => ((P.map f.op.toLoc).toFunctor).obj (F.obj x))
            (hscalar c s)) ≫
          (L.scalarRestriction f ((φ.app (op c)).hom s)).hom.app x ≫
          eqToHom (congrArg
            (fun a => ((L.scalar d a).obj (((P.map f.op.toLoc).toFunctor).obj x)))
            hφ)) ∧
      (∀ (c : C) (x : P.obj ⟨op c⟩)
        (hscalar : ∀ (T : C) (t : R.obj.obj (op T)),
          L'.scalar T t = L.scalar T ((φ.app (op T)).hom t)),
        (L'.scalarOne c).hom.app x =
          eqToHom (congrArg (fun F => F.obj x) (hscalar c 1)) ≫
          eqToHom (congrArg (fun a => ((L.scalar c a).obj x))
            (map_one (φ.app (op c)).hom)) ≫
          (L.scalarOne c).hom.app x) ∧
      (∀ (c : C) (x : P.obj ⟨op c⟩)
        (hscalar : ∀ (T : C) (t : R.obj.obj (op T)),
          L'.scalar T t = L.scalar T ((φ.app (op T)).hom t))
        (hmono : ∀ c : C, L'.monoidal c = L.monoidal c),
        (L'.scalarZero c).hom.app x =
          eqToHom (congrArg (fun F => F.obj x) (hscalar c 0)) ≫
          eqToHom (congrArg (fun a => ((L.scalar c a).obj x))
            (map_zero (φ.app (op c)).hom)) ≫
          (L.scalarZero c).hom.app x ≫
          eqToHom (congrArg (fun M => (@MonoidalCategoryStruct.tensorUnit _ _
            (@Monoidal.functorCategoryMonoidalStruct _ _ _ _ M)).obj x)
            (hmono c).symm)) ∧
      (∀ (c : C) (s t : R.obj.obj (op c)) (x : P.obj ⟨op c⟩)
        (hscalar : ∀ (T : C) (u : R.obj.obj (op T)),
          L'.scalar T u = L.scalar T ((φ.app (op T)).hom u)),
        (L'.scalarMul c s t).hom.app x =
          eqToHom (congrArg (fun F => F.obj x) (hscalar c (s * t))) ≫
          eqToHom (congrArg (fun a => ((L.scalar c a).obj x))
            (map_mul (φ.app (op c)).hom s t)) ≫
          (L.scalarMul c ((φ.app (op c)).hom s) ((φ.app (op c)).hom t)).hom.app x ≫
          eqToHom (show ((L.scalar c ((φ.app (op c)).hom t) ⋙
              L.scalar c ((φ.app (op c)).hom s)).obj x) =
            ((L.scalar c ((φ.app (op c)).hom s)).obj
              (((L.scalar c ((φ.app (op c)).hom t)).obj x)))
            from Functor.comp_obj _ _ _) ≫
          eqToHom (congrArg
            (fun F => F.obj (((L.scalar c ((φ.app (op c)).hom t)).obj x)))
            (hscalar c s).symm) ≫
          eqToHom (congrArg
            (fun F => ((L'.scalar c s).obj (F.obj x)))
            (hscalar c t).symm) ≫
          eqToHom (show ((L'.scalar c s).obj ((L'.scalar c t).obj x)) =
            ((L'.scalar c t ⋙ L'.scalar c s).obj x)
            from (Functor.comp_obj _ _ _).symm)) ∧
      (∀ (c : C) (s : R.obj.obj (op c))
        (hscalar : ∀ (T : C) (t : R.obj.obj (op T)),
          L'.scalar T t = L.scalar T ((φ.app (op T)).hom t))
        (hmono : ∀ c : C, L'.monoidal c = L.monoidal c),
        @Functor.LaxMonoidal.ε _ _ _ _ _ _ (L'.scalar c s)
          (L'.scalarMonoidal c s).toLaxMonoidal =
          eqToHom (congrArg (fun M => @MonoidalCategoryStruct.tensorUnit _ _
            M.toMonoidalCategoryStruct) (hmono c)) ≫
          @Functor.LaxMonoidal.ε _ _ _ _ _ _ (L.scalar c ((φ.app (op c)).hom s))
            (L.scalarMonoidal c ((φ.app (op c)).hom s)).toLaxMonoidal ≫
          eqToHom (congrArg (fun M => ((L.scalar c ((φ.app (op c)).hom s)).obj
            (@MonoidalCategoryStruct.tensorUnit _ _ M.toMonoidalCategoryStruct)))
            (hmono c).symm) ≫
          eqToHom (congrArg (fun F => F.obj
            (@MonoidalCategoryStruct.tensorUnit _ _
              (L'.monoidal c).toMonoidalCategoryStruct)) (hscalar c s).symm)) := by
  classical
  have hφ_nat : ∀ {c d : C} (f : d ⟶ c) (s : R.obj.obj (op c)),
      O.obj.map f.op ((φ.app (op c)).hom s) = (φ.app (op d)).hom (R.obj.map f.op s) := by
    intro c d f s
    have h := congrArg (fun (g : R.obj.obj (op c) ⟶ O.obj.obj (op d)) => g s) (φ.naturality f.op)
    exact h.symm
  refine ⟨{
    groupoid := L.groupoid
    isStack := L.isStack
    monoidal := L.monoidal
    symmetric := L.symmetric
    tensorInvertible := L.tensorInvertible
    restrictionMonoidal := L.restrictionMonoidal
    restrictionIdMonoidal := L.restrictionIdMonoidal
    restrictionCompMonoidal := L.restrictionCompMonoidal
    scalar := fun c s => L.scalar c ((φ.app (op c)).hom s)
    scalarMonoidal := fun c s => L.scalarMonoidal c ((φ.app (op c)).hom s)
    scalarBraided := fun c s => L.scalarBraided c ((φ.app (op c)).hom s)
    scalarMul := fun c s t =>
      eqToIso (congrArg (L.scalar c) (map_mul (φ.app (op c)).hom s t)) ≪≫
        L.scalarMul c ((φ.app (op c)).hom s) ((φ.app (op c)).hom t)
    scalarAdd := fun c s t =>
      eqToIso (congrArg (L.scalar c) (map_add (φ.app (op c)).hom s t)) ≪≫
        L.scalarAdd c ((φ.app (op c)).hom s) ((φ.app (op c)).hom t)
    scalarOne := fun c =>
      eqToIso (congrArg (L.scalar c) (map_one (φ.app (op c)).hom)) ≪≫
        L.scalarOne c
    scalarZero := fun c =>
      eqToIso (congrArg (L.scalar c) (map_zero (φ.app (op c)).hom)) ≪≫
        L.scalarZero c
    scalarMulMonoidal := fun c s t => by
      generalize h : map_mul (φ.app (op c)).hom s t = hab
      clear h
      generalize (φ.app (op c)).hom (s * t) = ab at hab ⊢
      subst hab
      simpa using L.scalarMulMonoidal c ((φ.app (op c)).hom s) ((φ.app (op c)).hom t)
    scalarOneMonoidal := fun c => by
      generalize h : map_one (φ.app (op c)).hom = ho
      clear h
      generalize (φ.app (op c)).hom 1 = o at ho ⊢
      subst ho
      simpa using L.scalarOneMonoidal c
    scalarAdd_unit := fun c s t => by
      generalize h : map_add (φ.app (op c)).hom s t = hab
      clear h
      generalize (φ.app (op c)).hom (s + t) = ab at hab ⊢
      subst hab
      simpa using L.scalarAdd_unit c ((φ.app (op c)).hom s) ((φ.app (op c)).hom t)
    scalarAdd_tensor := fun c s t x y => by
      generalize h : map_add (φ.app (op c)).hom s t = hab
      clear h
      generalize (φ.app (op c)).hom (s + t) = ab at hab ⊢
      subst hab
      simpa using L.scalarAdd_tensor c ((φ.app (op c)).hom s) ((φ.app (op c)).hom t) x y
    scalarZero_unit := fun c => by
      generalize h : map_zero (φ.app (op c)).hom = hz
      clear h
      generalize (φ.app (op c)).hom 0 = z at hz ⊢
      subst hz
      simpa using L.scalarZero_unit c
    scalarZero_tensor := fun c x y => by
      generalize h : map_zero (φ.app (op c)).hom = hz
      clear h
      generalize (φ.app (op c)).hom 0 = z at hz ⊢
      subst hz
      simpa using L.scalarZero_tensor c x y
    mul_assoc := fun c s t r x => by
      generalize h1 : map_mul (φ.app (op c)).hom (s * t) r = h_ab_r
      generalize h2 : map_mul (φ.app (op c)).hom s t = h_a_b
      generalize h3 : map_mul (φ.app (op c)).hom s (t * r) = h_a_br
      generalize h4 : map_mul (φ.app (op c)).hom t r = h_b_r
      generalize hp : congrArg (fun a => (L.scalar c ((φ.app (op c)).hom a)).obj x)
        (_root_.mul_assoc s t r) = p
      clear h1 h2 h3 h4 hp
      generalize (φ.app (op c)).hom ((s * t) * r) = x1 at h_ab_r p ⊢
      generalize (φ.app (op c)).hom (s * (t * r)) = x2 at h_a_br p ⊢
      generalize (φ.app (op c)).hom (s * t) = ab at h_ab_r h_a_b ⊢
      generalize (φ.app (op c)).hom (t * r) = br at h_a_br h_b_r ⊢
      subst h_ab_r h_a_b h_a_br h_b_r
      simpa using L.mul_assoc c ((φ.app (op c)).hom s) ((φ.app (op c)).hom t)
        ((φ.app (op c)).hom r) x
    one_mul := fun c s x => by
      generalize h1 : map_mul (φ.app (op c)).hom 1 s = h_os
      generalize h2 : map_one (φ.app (op c)).hom = h_o
      generalize hp : congrArg (fun a => (L.scalar c ((φ.app (op c)).hom a)).obj x)
        (_root_.one_mul s) = p
      clear h1 h2 hp
      generalize (φ.app (op c)).hom (1 * s) = os at h_os p ⊢
      generalize (φ.app (op c)).hom 1 = o at h_os h_o ⊢
      subst h_os h_o
      simpa using L.one_mul c ((φ.app (op c)).hom s) x
    mul_one := fun c s x => by
      generalize h1 : map_mul (φ.app (op c)).hom s 1 = h_so
      generalize h2 : map_one (φ.app (op c)).hom = h_o
      generalize hp : congrArg (fun a => (L.scalar c ((φ.app (op c)).hom a)).obj x)
        (_root_.mul_one s) = p
      clear h1 h2 hp
      generalize (φ.app (op c)).hom (s * 1) = so at h_so p ⊢
      generalize (φ.app (op c)).hom 1 = o at h_so h_o ⊢
      subst h_so h_o
      simpa using L.mul_one c ((φ.app (op c)).hom s) x
    add_assoc := fun c s t r x => by
      generalize h1 : map_add (φ.app (op c)).hom (s + t) r = h_ab_r
      generalize h2 : map_add (φ.app (op c)).hom s t = h_a_b
      generalize h3 : map_add (φ.app (op c)).hom s (t + r) = h_a_br
      generalize h4 : map_add (φ.app (op c)).hom t r = h_b_r
      generalize hp : congrArg (fun a => (L.scalar c ((φ.app (op c)).hom a)).obj x)
        (_root_.add_assoc s t r) = p
      clear h1 h2 h3 h4 hp
      generalize (φ.app (op c)).hom ((s + t) + r) = x1 at h_ab_r p ⊢
      generalize (φ.app (op c)).hom (s + (t + r)) = x2 at h_a_br p ⊢
      generalize (φ.app (op c)).hom (s + t) = ab at h_ab_r h_a_b ⊢
      generalize (φ.app (op c)).hom (t + r) = br at h_a_br h_b_r ⊢
      subst h_ab_r h_a_b h_a_br h_b_r
      simpa using L.add_assoc c ((φ.app (op c)).hom s) ((φ.app (op c)).hom t)
        ((φ.app (op c)).hom r) x
    zero_add := fun c s x => by
      generalize h1 : map_add (φ.app (op c)).hom 0 s = h_zs
      generalize h2 : map_zero (φ.app (op c)).hom = h_z
      generalize hp : congrArg (fun a => (L.scalar c ((φ.app (op c)).hom a)).obj x)
        (_root_.zero_add s) = p
      clear h1 h2 hp
      generalize (φ.app (op c)).hom (0 + s) = zs at h_zs p ⊢
      generalize (φ.app (op c)).hom 0 = z at h_zs h_z ⊢
      subst h_zs h_z
      simpa using L.zero_add c ((φ.app (op c)).hom s) x
    add_zero := fun c s x => by
      generalize h1 : map_add (φ.app (op c)).hom s 0 = h_sz
      generalize h2 : map_zero (φ.app (op c)).hom = h_z
      generalize hp : congrArg (fun a => (L.scalar c ((φ.app (op c)).hom a)).obj x)
        (_root_.add_zero s) = p
      clear h1 h2 hp
      generalize (φ.app (op c)).hom (s + 0) = sz at h_sz p ⊢
      generalize (φ.app (op c)).hom 0 = z at h_sz h_z ⊢
      subst h_sz h_z
      simpa using L.add_zero c ((φ.app (op c)).hom s) x
    add_comm := fun c s t x => by
      generalize h1 : map_add (φ.app (op c)).hom s t = h_ab
      generalize h2 : map_add (φ.app (op c)).hom t s = h_ba
      generalize hp : congrArg (fun a => (L.scalar c ((φ.app (op c)).hom a)).obj x)
        (_root_.add_comm s t) = p
      clear h1 h2 hp
      generalize (φ.app (op c)).hom (s + t) = ab at h_ab p ⊢
      generalize (φ.app (op c)).hom (t + s) = ba at h_ba p ⊢
      subst h_ab h_ba
      simpa using L.add_comm c ((φ.app (op c)).hom s) ((φ.app (op c)).hom t) x
    mul_add := fun c s t r x => by
      generalize h1 : map_mul (φ.app (op c)).hom s (t + r) = h_a_br
      generalize h2 : map_add (φ.app (op c)).hom t r = h_br
      generalize h3 : map_add (φ.app (op c)).hom (s * t) (s * r) = h_ab_ar
      generalize h4 : map_mul (φ.app (op c)).hom s t = h_ab
      generalize h5 : map_mul (φ.app (op c)).hom s r = h_ar
      generalize hp : congrArg (fun a => (L.scalar c ((φ.app (op c)).hom a)).obj x)
        (_root_.mul_add s t r) = p
      clear h1 h2 h3 h4 h5 hp
      generalize (φ.app (op c)).hom (s * (t + r)) = x1 at h_a_br p ⊢
      generalize (φ.app (op c)).hom (s * t + s * r) = x2 at h_ab_ar p ⊢
      generalize (φ.app (op c)).hom (t + r) = br at h_a_br h_br ⊢
      generalize (φ.app (op c)).hom (s * t) = ab at h_ab_ar h_ab ⊢
      generalize (φ.app (op c)).hom (s * r) = ar at h_ab_ar h_ar ⊢
      subst h_a_br h_br h_ab_ar h_ab h_ar
      simpa using L.mul_add c ((φ.app (op c)).hom s) ((φ.app (op c)).hom t)
        ((φ.app (op c)).hom r) x
    add_mul := fun c s t r x => by
      generalize h1 : map_mul (φ.app (op c)).hom (s + t) r = h_ab_r
      generalize h2 : map_add (φ.app (op c)).hom s t = h_ab
      generalize h3 : map_add (φ.app (op c)).hom (s * r) (t * r) = h_ar_br
      generalize h4 : map_mul (φ.app (op c)).hom s r = h_ar
      generalize h5 : map_mul (φ.app (op c)).hom t r = h_br
      generalize hp : congrArg (fun a => (L.scalar c ((φ.app (op c)).hom a)).obj x)
        (_root_.add_mul s t r) = p
      clear h1 h2 h3 h4 h5 hp
      generalize (φ.app (op c)).hom ((s + t) * r) = x1 at h_ab_r p ⊢
      generalize (φ.app (op c)).hom (s * r + t * r) = x2 at h_ar_br p ⊢
      generalize (φ.app (op c)).hom (s + t) = ab at h_ab_r h_ab ⊢
      generalize (φ.app (op c)).hom (s * r) = ar at h_ar_br h_ar ⊢
      generalize (φ.app (op c)).hom (t * r) = br at h_ar_br h_br ⊢
      subst h_ab_r h_ab h_ar_br h_ar h_br
      simpa using L.add_mul c ((φ.app (op c)).hom s) ((φ.app (op c)).hom t)
        ((φ.app (op c)).hom r) x
    mul_zero := fun c s x => by
      generalize h1 : map_mul (φ.app (op c)).hom s 0 = h_sz
      generalize h2 : map_zero (φ.app (op c)).hom = h_z
      generalize hp : congrArg (fun a => (L.scalar c ((φ.app (op c)).hom a)).obj x)
        (MulZeroClass.mul_zero s) = p
      clear h1 h2 hp
      generalize (φ.app (op c)).hom (s * 0) = sz at h_sz p ⊢
      generalize (φ.app (op c)).hom 0 = z at h_sz h_z p ⊢
      subst h_sz h_z
      simpa using L.mul_zero c ((φ.app (op c)).hom s) x
    zero_mul := fun c s x => by
      generalize h1 : map_mul (φ.app (op c)).hom 0 s = h_zs
      generalize h2 : map_zero (φ.app (op c)).hom = h_z
      generalize hp : congrArg (fun a => (L.scalar c ((φ.app (op c)).hom a)).obj x)
        (MulZeroClass.zero_mul s) = p
      clear h1 h2 hp
      generalize (φ.app (op c)).hom (0 * s) = zs at h_zs p ⊢
      generalize (φ.app (op c)).hom 0 = z at h_zs h_z p ⊢
      subst h_zs h_z
      simpa using L.zero_mul c ((φ.app (op c)).hom s) x
    scalarRestriction := fun {c d} f s =>
      L.scalarRestriction f ((φ.app (op c)).hom s) ≪≫
        eqToIso (congrArg (fun a => (P.map f.op.toLoc).toFunctor ⋙ L.scalar d a) (hφ_nat f s))
    scalarRestrictionMonoidal := fun {c d} f s => by
      dsimp only
      generalize h : hφ_nat f s = hf
      clear h
      generalize (φ.app (op d)).hom (R.obj.map f.op s) = fs at hf ⊢
      subst hf
      simpa using L.scalarRestrictionMonoidal f ((φ.app (op c)).hom s)
    restriction_mul := fun {c d} f s t x => by
      dsimp only
      generalize h1 : hφ_nat f (s * t) = h_fst
      generalize h2 : hφ_nat f s = h_fs
      generalize h3 : hφ_nat f t = h_ft
      generalize h4 : map_mul (φ.app (op c)).hom s t = h_st
      generalize h5 : map_mul (φ.app (op d)).hom (R.obj.map f.op s) (R.obj.map f.op t) = h_fs_ft
      generalize hp : congrArg
        (fun a => (L.scalar d ((φ.app (op d)).hom a)).obj ((P.map f.op.toLoc).toFunctor.obj x))
        (map_mul (R.obj.map f.op).hom s t) = p
      clear h1 h2 h3 h4 h5 hp
      generalize (φ.app (op d)).hom (R.obj.map f.op (s * t)) = x1 at h_fst p ⊢
      generalize (φ.app (op d)).hom (R.obj.map f.op s * R.obj.map f.op t) = x2 at h_fs_ft p ⊢
      generalize (φ.app (op d)).hom (R.obj.map f.op s) = fs at h_fs h_fs_ft ⊢
      generalize (φ.app (op d)).hom (R.obj.map f.op t) = ft at h_ft h_fs_ft ⊢
      generalize (φ.app (op c)).hom (s * t) = st at h_fst h_st ⊢
      subst h_st h_fst h_fs h_ft h_fs_ft
      simpa using L.restriction_mul f ((φ.app (op c)).hom s) ((φ.app (op c)).hom t) x
    restriction_add := fun {c d} f s t x => by
      dsimp only
      generalize h1 : hφ_nat f (s + t) = h_fst
      generalize h2 : hφ_nat f s = h_fs
      generalize h3 : hφ_nat f t = h_ft
      generalize h4 : map_add (φ.app (op c)).hom s t = h_st
      generalize h5 : map_add (φ.app (op d)).hom (R.obj.map f.op s) (R.obj.map f.op t) = h_fs_ft
      generalize hp : congrArg
        (fun a => (L.scalar d ((φ.app (op d)).hom a)).obj ((P.map f.op.toLoc).toFunctor.obj x))
        (map_add (R.obj.map f.op).hom s t) = p
      clear h1 h2 h3 h4 h5 hp
      generalize (φ.app (op d)).hom (R.obj.map f.op (s + t)) = x1 at h_fst p ⊢
      generalize (φ.app (op d)).hom (R.obj.map f.op s + R.obj.map f.op t) = x2 at h_fs_ft p ⊢
      generalize (φ.app (op d)).hom (R.obj.map f.op s) = fs at h_fs h_fs_ft ⊢
      generalize (φ.app (op d)).hom (R.obj.map f.op t) = ft at h_ft h_fs_ft ⊢
      generalize (φ.app (op c)).hom (s + t) = st at h_fst h_st ⊢
      subst h_st h_fst h_fs h_ft h_fs_ft
      simpa using L.restriction_add f ((φ.app (op c)).hom s) ((φ.app (op c)).hom t) x
    restriction_one := fun {c d} f x => by
      dsimp only
      generalize h1 : hφ_nat f 1 = h_f1
      generalize h2 : map_one (φ.app (op c)).hom = h_1c
      generalize h3 : map_one (φ.app (op d)).hom = h_1d
      generalize hp : congrArg
        (fun a => (L.scalar d ((φ.app (op d)).hom a)).obj ((P.map f.op.toLoc).toFunctor.obj x))
        (map_one (R.obj.map f.op).hom) = p
      clear h1 h2 h3 hp
      generalize (φ.app (op d)).hom (R.obj.map f.op 1) = f1 at h_f1 p ⊢
      generalize (φ.app (op c)).hom 1 = o1 at h_f1 h_1c ⊢
      generalize (φ.app (op d)).hom 1 = o2 at h_1d p ⊢
      subst h_1c h_f1 h_1d
      simpa using L.restriction_one f x
    restriction_zero := fun {c d} f x => by
      dsimp only
      generalize h1 : hφ_nat f 0 = h_f0
      generalize h2 : map_zero (φ.app (op c)).hom = h_0c
      generalize h3 : map_zero (φ.app (op d)).hom = h_0d
      generalize hp : congrArg
        (fun a => (L.scalar d ((φ.app (op d)).hom a)).obj ((P.map f.op.toLoc).toFunctor.obj x))
        (map_zero (R.obj.map f.op).hom) = p
      clear h1 h2 h3 hp
      generalize (φ.app (op d)).hom (R.obj.map f.op 0) = f0 at h_f0 p ⊢
      generalize (φ.app (op c)).hom 0 = z1 at h_f0 h_0c ⊢
      generalize (φ.app (op d)).hom 0 = z2 at h_0d p ⊢
      subst h_0c h_f0 h_0d
      simpa using L.restriction_zero f x
    restriction_id := fun c s x => by
      have aux : ∀ (a b : O.obj.obj (op c)) (h : O.obj.map (𝟙 c).op a = b)
          (p : (L.scalar c b).obj ((P.map (𝟙 c).op.toLoc).toFunctor.obj x) =
            (L.scalar c a).obj ((P.map (𝟙 c).op.toLoc).toFunctor.obj x)),
          (L.scalarRestriction (𝟙 c) a ≪≫
            eqToIso (congrArg (fun u => (P.map (𝟙 c).op.toLoc).toFunctor ⋙ L.scalar c u) h)).hom.app x ≫
            eqToHom p ≫
            (L.scalar c a).map ((P.mapId ⟨op c⟩).hom.toNatTrans.app x) =
          (P.mapId ⟨op c⟩).hom.toNatTrans.app ((L.scalar c a).obj x) := by
        rintro a _ rfl p
        simp only [eqToIso_refl, Iso.trans_refl]
        exact L.restriction_id c a x
      exact aux ((φ.app (op c)).hom s) ((φ.app (op c)).hom (R.obj.map (𝟙 c).op s))
        (hφ_nat (𝟙 c) s) _
    restriction_comp := fun {c d e} f g s x => by
      have aux : ∀ (a : O.obj.obj (op c)) (b : O.obj.obj (op d)) (u v : O.obj.obj (op e))
          (hb : O.obj.map f.op a = b)
          (hu : O.obj.map (g ≫ f).op a = u)
          (hv : O.obj.map g.op b = v)
          (p : (L.scalar e u).obj ((P.map (g ≫ f).op.toLoc).toFunctor.obj x) =
            (L.scalar e v).obj ((P.map (g ≫ f).op.toLoc).toFunctor.obj x)),
          (L.scalarRestriction (g ≫ f) a ≪≫
            eqToIso (congrArg (fun r => (P.map (g ≫ f).op.toLoc).toFunctor ⋙ L.scalar e r) hu)).hom.app x ≫
            eqToHom p ≫
            (L.scalar e v).map ((P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) =
          (P.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((L.scalar c a).obj x) ≫
            (P.map g.op.toLoc).toFunctor.map
              ((L.scalarRestriction f a ≪≫
                eqToIso (congrArg (fun r => (P.map f.op.toLoc).toFunctor ⋙ L.scalar d r) hb)).hom.app x) ≫
            (L.scalarRestriction g b ≪≫
              eqToIso (congrArg (fun r => (P.map g.op.toLoc).toFunctor ⋙ L.scalar e r) hv)).hom.app
                ((P.map f.op.toLoc).toFunctor.obj x) := by
        rintro a _ _ _ rfl rfl rfl p
        simp only [eqToIso_refl, Iso.trans_refl]
        exact L.restriction_comp f g a x
      exact aux ((φ.app (op c)).hom s) ((φ.app (op d)).hom (R.obj.map f.op s))
        ((φ.app (op e)).hom (R.obj.map (g ≫ f).op s))
        ((φ.app (op e)).hom (R.obj.map g.op (R.obj.map f.op s)))
        (hφ_nat f s) (hφ_nat (g ≫ f) s) (hφ_nat g (R.obj.map f.op s)) _
  }, fun T s => ⟨Iso.refl _⟩, ⟨fun T s => rfl⟩, fun c => rfl,
    fun c => HEq.rfl, fun f => HEq.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro c d f s x hφ hscalar
    rw [show hφ = hφ_nat f s from Subsingleton.elim _ _,
      show hscalar c s = Eq.refl _ from Subsingleton.elim _ _,
      show hscalar d (R.obj.map f.op s) = Eq.refl _ from Subsingleton.elim _ _]
    simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app, eqToHom_refl, Category.id_comp,
      Category.comp_id] <;> exact rfl
  · intro c x hscalar
    rw [show hscalar c 1 = Eq.refl _ from Subsingleton.elim _ _]
    simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app, eqToHom_refl, Category.id_comp] <;> exact rfl
  · intro c x hscalar hmono
    rw [show hscalar c 0 = Eq.refl _ from Subsingleton.elim _ _,
      show hmono c = Eq.refl _ from Subsingleton.elim _ _]
    simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app, eqToHom_refl, Category.id_comp, Category.comp_id] <;> exact rfl
  · intro c s t x hscalar
    rw [show hscalar c (s * t) = Eq.refl _ from Subsingleton.elim _ _,
      show hscalar c s = Eq.refl _ from Subsingleton.elim _ _,
      show hscalar c t = Eq.refl _ from Subsingleton.elim _ _]
    simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app, eqToHom_refl, Category.id_comp,
      Category.comp_id] <;> exact rfl
  · intro c s hscalar hmono
    rw [show hscalar c s = Eq.refl _ from Subsingleton.elim _ _,
      show hmono c = Eq.refl _ from Subsingleton.elim _ _]
    change @Functor.LaxMonoidal.ε _ _ _ _ _ _ (L.scalar c ((φ.app (op c)).hom s))
        (L.scalarMonoidal c ((φ.app (op c)).hom s)).toLaxMonoidal =
      𝟙 _ ≫ @Functor.LaxMonoidal.ε _ _ _ _ _ _ (L.scalar c ((φ.app (op c)).hom s))
        (L.scalarMonoidal c ((φ.app (op c)).hom s)).toLaxMonoidal ≫ 𝟙 _ ≫ 𝟙 _
    simp

end HodgeAtoms.Stack
