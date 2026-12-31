module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.section_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
public import StacksFrontier.Deformation.AlgebraExtension.Basic
public section
open CategoryTheory Limits Opposite Stacks.Deformation
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Realize the given square-zero quotient as an algebra extension by its
actual conormal module, with the normalization on kernel classes. -/
theorem traceKernel_squareZero_algebraExtension
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A B : Sheaf J CommRingCat.{u+1}} (φ : A ⟶ B)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    (hs : Sheaf.IsLocallySurjective φ) (hq : cotangentStructureKernelSquareZero φ) :
    let M := cotangentKernelInQuotientRing φ
    ∃ (m : (SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat RingCat)).map φ)).obj M ⟶
        SheafOfModules.unit (ringCatSheaf A))
      (sq : ∀ U : Cᵒᵖ, (RingHom.ker (φ.hom.app U).hom) ^ 2 = ⊥)
      (hz : ∀ (U : Cᵒᵖ) (x : M.val.obj U), φ.hom.app U ((m.val.app U x) : A.obj.obj U) = 0)
      (hu : ∀ (U : Cᵒᵖ) (x : A.obj.obj U), φ.hom.app U x = 0 →
        ∃! y : M.val.obj U, ((m.val.app U y) : A.obj.obj U) = x),
      ∀ {R : Sheaf J CommRingCat.{u+1}} (a : R ⟶ B) (b : R ⟶ A) (hb : b ≫ φ = a),
      let P : AlgebraExtension a M := ⟨A,φ,hs,sq,b,hb,m,hz,hu⟩
      ∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
        P.incl (U := op V) (cotangentKernelSectionClass φ s) = cotangentKernelSectionValue φ s := by
  intro M
  obtain ⟨m,hm,im,rm,sm⟩ := (cotangentSquareZeroKernel_existsUnique φ hs hq).exists
  have sq (U : Cᵒᵖ) : (RingHom.ker (φ.hom.app U).hom) ^ 2 = ⊥ := by
    rw [pow_two]
    apply bot_unique
    refine Ideal.mul_le.mpr fun x hx y hy => Ideal.mem_bot.mpr ?_
    obtain ⟨s,hs⟩ := (rm U.unop x).mp (RingHom.mem_ker.mp hx)
    obtain ⟨t,ht⟩ := (rm U.unop y).mp (RingHom.mem_ker.mp hy)
    subst x y
    exact sm U.unop s t
  have hz (U : Cᵒᵖ) (x : M.val.obj U) : φ.hom.app U ((m.val.app U x) : A.obj.obj U) = 0 :=
    (rm U.unop _).mpr ⟨x,rfl⟩
  have hu (U : Cᵒᵖ) (x : A.obj.obj U) (hx : φ.hom.app U x = 0) :
      ∃! y : M.val.obj U, ((m.val.app U y) : A.obj.obj U) = x := by
    obtain ⟨y,hy⟩ := (rm U.unop x).mp hx
    exact ⟨y,hy,fun z hz => im U.unop (hz.trans hy.symm)⟩
  refine ⟨m,sq,hz,hu,?_⟩
  intro R a b hb P V s
  exact cotangentKernelSectionClass_value φ s (m.val.app _) (hm V s)

end HodgeAtoms.Stack
