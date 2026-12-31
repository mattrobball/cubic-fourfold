module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import StacksFrontier.CategoryTheory.Sites.Modules.ConormalIdealRestriction
import StacksFrontier.CategoryTheory.Sites.Modules.ConormalClassLocal
import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonArrow
import StacksFrontier.Homology.DerivedCategory.LocallySmall
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero

/-!
# The conormal sheaf of a surjection with square-zero kernel

If the kernel of a surjection of ring sheaves `φ : A ⟶ B` has square zero, every section of the conormal
sheaf is the class of one section of the kernel, and this section is additive, semilinear and natural.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} (φ : A ⟶ B)

/-- The kernel of a surjection with square-zero kernel is a module over the target. -/
private theorem exists_kernel_module (hφ : Sheaf.IsLocallySurjective φ)
    (sq : ∀ (V : C) (x y : A.obj.obj (op V)), x ∈ Stacks.Sites.Conormal.kernelIdeal φ.hom (op V) →
      y ∈ Stacks.Sites.Conormal.kernelIdeal φ.hom (op V) → x * y = 0) :
    ∃ (N : SheafOfModules.{u + 1} (ringCatSheaf B)) (m : ∀ V : C, N.val.obj (op V) → A.obj.obj (op V)),
      (∀ V x y, m V (x + y) = m V x + m V y) ∧
      (∀ (V : C) (a : A.obj.obj (op V)) (x : N.val.obj (op V)),
        m V ((show (ringCatSheaf B).obj.obj (op V) from φ.hom.app (op V) a) • x) = a * m V x) ∧
      (∀ (V V' : C) (f : V' ⟶ V) (x : N.val.obj (op V)),
        m V' (N.val.map f.op x) = A.obj.map f.op (m V x)) ∧
      (∀ V, Function.Injective (m V)) ∧
      ∀ (V : C) (a : A.obj.obj (op V)), φ.hom.app (op V) a = 0 ↔ ∃ x, m V x = a := by
  have sq' : cotangentStructureKernelSquareZero φ := by
    intro V s t
    have hk : ∀ s, φ.hom.app (op V) ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C)
        ((sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
          (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app (ringCatSheaf B)))).val.app
            (op V) s) = 0 := fun s =>
      congrArg (fun f => (f.val.app (op V)).hom s) (kernel.condition (SheafOfModules.unitToPushforwardObjUnit
        (F := 𝟭 C) ((sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
          (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app (ringCatSheaf B))))
    exact sq V _ _ (hk s) (hk t)
  let _ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B)) :=
    Stacks.SheafOfModules.hasDerivedCategory _
  obtain ⟨m, ⟨-, inj, ker, -⟩, -⟩ := cotangentSquareZeroKernel_existsUnique φ hφ sq'
  refine ⟨cotangentKernelInQuotientRing φ, fun V => (m.val.app (op V)).hom, fun V x y => ?_, fun V a x => ?_,
    fun V V' f x => ?_, inj, ker⟩
  · exact map_add (m.val.app (op V)).hom x y
  · exact (m.val.app (op V)).hom.map_smul (show (ringCatSheaf A).obj.obj (op V) from a) x
  · exact PresheafOfModules.naturality_apply m.val f.op x

set_option hygiene false in
set_option quotPrecheck false in
/-- The conormal class of a section of the kernel. -/
local notation "Cls" => Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ

set_option hygiene false in
set_option quotPrecheck false in
/-- The conormal sheaf of the surjection. -/
local notation "Con" => Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} J A B φ

variable [Sheaf.IsLocallySurjective φ]

/-- A map from the kernel to a module, additive, semilinear and natural, extends to the conormal sheaf. -/
private theorem exists_conormal_desc (N : SheafOfModules.{u + 1} (ringCatSheaf B))
    (r : ∀ V : C, Stacks.Sites.Conormal.kernelIdeal φ.hom (op V) → N.val.obj (op V))
    (radd : ∀ V x y, r V (x + y) = r V x + r V y)
    (rsmul : ∀ (V : C) (a : A.obj.obj (op V)) (x : Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)),
      r V (a • x) = (show (ringCatSheaf B).obj.obj (op V) from φ.hom.app (op V) a) • r V x)
    (rmap : ∀ (V V' : C) (f : V' ⟶ V) (x : Stacks.Sites.Conormal.kernelIdeal φ.hom (op V))
      (hx : A.obj.map f.op x.val ∈ Stacks.Sites.Conormal.kernelIdeal φ.hom (op V')),
      r V' ⟨_, hx⟩ = N.val.map f.op (r V x)) :
    ∃ d : Con ⟶ N, ∀ (V : C) (x : Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)),
      (d.val.app (op V)).hom (Cls (op V) x) = r V x := by
  let ρ : Stacks.Sites.Conormal.IdealRestriction.{u + 1, u + 1, u + 1, u + 1} φ N :=
    { app := fun X => AddMonoidHom.mk' (r X.unop) (radd X.unop)
      app_smul := fun X a x => rsmul X.unop a x
      app_map := fun {X Y} f x => rmap X.unop Y.unop f.unop x _ }
  exact ⟨Stacks.Sites.Conormal.conormalDesc.{u + 1, u + 1, u + 1, u + 1} φ N ρ, fun V x =>
    Stacks.Sites.Conormal.conormalDesc_toAssociatedModule.{u + 1, u + 1, u + 1, u + 1} φ N ρ (op V) x⟩

omit [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- Two sections of a sheaf of modules that agree on a covering sieve are equal. -/
private theorem section_ext_of_sieve (N : SheafOfModules.{u + 1} (ringCatSheaf B)) {V : C}
    (S : Sieve V) (hS : S ∈ J V) (x y : N.val.obj (op V))
    (h : ∀ (V' : C) (f : V' ⟶ V), S f → N.val.map f.op x = N.val.map f.op y) : x = y :=
  ((isSheaf_iff_isSheaf_of_type J _).1 (((SheafOfModules.toSheaf (ringCatSheaf B) ⋙
    sheafCompose J (forget AddCommGrpCat.{u + 1})).obj N).property) S hS).isSeparatedFor.ext
    fun {V'} f hf => h V' f hf

/-- Let `φ : A ⟶ B` be a surjection of ring sheaves whose kernel has square zero. There is an additive,
`A`-semilinear and natural map `m` from the conormal sheaf to `A` with values in the kernel, such that
every section `x` of the conormal sheaf is the class of `m x`. -/
@[blueprint "conormal_section_of_square_zero_kernel"]
theorem exists_conormal_section_of_square_zero
    (sq : ∀ (V : C) (x y : A.obj.obj (op V)), x ∈ Stacks.Sites.Conormal.kernelIdeal φ.hom (op V) →
      y ∈ Stacks.Sites.Conormal.kernelIdeal φ.hom (op V) → x * y = 0) :
    ∃ m : ∀ V : C, (Con).val.obj (op V) → A.obj.obj (op V),
      (∀ V x y, m V (x + y) = m V x + m V y) ∧
      (∀ (V : C) (a : A.obj.obj (op V)) (x : (Con).val.obj (op V)),
        m V ((show (Stacks.SheafOfModules.Tensor.ringSheaf B).obj.obj (op V) from φ.hom.app (op V) a) • x) = a * m V x) ∧
      (∀ (V V' : C) (f : V' ⟶ V) (x : (Con).val.obj (op V)),
        m V' ((Con).val.map f.op x) = A.obj.map f.op (m V x)) ∧
      ∃ hm : ∀ V x, m V x ∈ Stacks.Sites.Conormal.kernelIdeal φ.hom (op V),
        ∀ V x, Cls (op V) ⟨m V x, hm V x⟩ = x := by
  obtain ⟨N, m, madd, msmul, mmap, minj, mker⟩ := exists_kernel_module φ inferInstance sq
  choose r hr using fun (V : C) (x : Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)) =>
    (mker V x.val).1 x.property
  obtain ⟨d, hd⟩ := exists_conormal_desc φ N r
    (fun V x y => minj V (by rw [hr, madd, hr, hr]; rfl))
    (fun V a x => minj V (by rw [hr, msmul, hr]; rfl))
    (fun V V' f x hx => minj V' (by rw [hr, mmap, hr]))
  have hker : ∀ V x, m V ((d.val.app (op V)).hom x) ∈ Stacks.Sites.Conormal.kernelIdeal φ.hom (op V) :=
    fun V x => (mker V _).2 ⟨_, rfl⟩
  have hmap : ∀ (V V' : C) (f : V' ⟶ V) (x : (Con).val.obj (op V)),
      m V' ((d.val.app (op V')).hom ((Con).val.map f.op x)) =
        A.obj.map f.op (m V ((d.val.app (op V)).hom x)) := fun V V' f x =>
    (congrArg (m V') (PresheafOfModules.naturality_apply d.val f.op x)).trans (mmap V V' f _)
  refine ⟨fun V x => m V ((d.val.app (op V)).hom x), fun V x y => ?_, fun V a x => ?_, hmap, hker,
    fun V x => ?_⟩
  · exact (congrArg (m V) (map_add (d.val.app (op V)).hom x y)).trans (madd V _ _)
  · exact (congrArg (m V) ((d.val.app (op V)).hom.map_smul _ x)).trans (msmul V a _)
  · obtain ⟨S, hS, hex⟩ := Stacks.Sites.Conormal.exists_covering_conormalClass_eq.{u + 1, u + 1, u + 1, u + 1}
      J A A B (𝟙 A) φ V x
    refine section_ext_of_sieve Con S hS _ _ fun V' f hf => ?_
    obtain ⟨y, hy⟩ := hex V' f hf
    have hy' : Cls (op V') y = (Con).val.map f.op x := hy
    have h₁ : A.obj.map f.op (m V ((d.val.app (op V)).hom x)) = y.val := by
      rw [← hmap, ← hy', hd, hr]
    exact (Stacks.Sites.Conormal.conormalClass_map.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ f.op
      ⟨_, hker V x⟩ y h₁.symm).symm.trans hy'

end HodgeAtoms.Stack
