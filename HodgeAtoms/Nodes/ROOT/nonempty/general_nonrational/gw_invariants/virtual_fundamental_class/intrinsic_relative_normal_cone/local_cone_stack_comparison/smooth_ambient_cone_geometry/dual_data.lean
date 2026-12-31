module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Sites.Abelian
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.PullbackHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.linear_forms_dual_exact

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- `linearFormsDualExact` handed to a continuation: nothing has to be unpacked at the call site. -/
theorem dualData {Z : Prop} {U U' : Scheme.{u}} (h : U' ⟶ U)
    (I : U.Modules) (I' : U'.Modules)
    (W : FiniteLocallyFreeSheaf U) (W' Wq : FiniteLocallyFreeSheaf U')
    (d : I ⟶ W.obj) (d' : I' ⟶ W'.obj)
    (f : (Scheme.Modules.pullback h).obj I ⟶ I')
    (dq : (Scheme.Modules.pullback h).obj W.obj ⟶ W'.obj)
    (rq : W'.obj ⟶ Wq.obj)
    (hAL1 : f ≫ d' = (Scheme.Modules.pullback h).map d ≫ dq)
    (w : dq ≫ rq = 0)
    (hEx : (ShortComplex.mk dq rq w).ShortExact)
    (hSheafI : Presheaf.IsSheaf (Scheme.fppfTopology.over U) (LinearForms I (UnitModule U)))
    (hSheafI' : Presheaf.IsSheaf (Scheme.fppfTopology.over U') (LinearForms I' (UnitModule U'))) :
    let J := Scheme.fppfTopology.over U'
    let O := UnitModule U'
    let V' := W'.obj
    let Vh := (Scheme.Modules.pullback h).obj W.obj
    let Ih := (Scheme.Modules.pullback h).obj I
    let Vq := Wq.obj
    ∀ (kont : ∀ (sourceA sourceB targetA targetB AK : Sheaf J AddCommGrpCat.{u})
      (eA' : sourceA.obj ⋙ forget AddCommGrpCat ≅ LinearForms V' O)
      (eB' : sourceB.obj ⋙ forget AddCommGrpCat ≅ LinearForms I' O)
      (eA : targetA.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vh O)
      (eB : targetB.obj ⋙ forget AddCommGrpCat ≅ LinearForms Ih O)
      (eK : AK.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vq O),
      ∀ (additiveLaws : LinearFormsModelAdditive eA' ∧ LinearFormsModelAdditive eB' ∧
        LinearFormsModelAdditive eA ∧ LinearFormsModelAdditive eB ∧
        LinearFormsModelAdditive eK),
      ∀ (δ' : sourceA ⟶ sourceB) (δ : targetA ⟶ targetB)
        (φ₀ : sourceA ⟶ targetA) (φ₁ : sourceB ⟶ targetB) (ν : AK ⟶ sourceA)
        (comm : δ' ≫ φ₁ = φ₀ ≫ δ) (zero : ν ≫ φ₀ = 0),
      ∀ (dualLaws :
        (ShortComplex.mk ν φ₀ zero).ShortExact ∧
        IsDualLinearFormsMap dq eA' eA φ₀ ∧
        IsDualLinearFormsMap rq eK eA' ν ∧
        IsDualLinearFormsMap f eB' eB φ₁ ∧
        IsDualLinearFormsMap d' eA' eB' δ' ∧
        IsDualLinearFormsMap ((Scheme.Modules.pullback h).map d) eA eB δ), Z), Z := by
  intro J O V' Vh Ih Vq kont
  obtain ⟨sourceA, sourceB, targetA, targetB, AK, eA', eB', eA, eB, eK,
      hAdd, δ', δ, φ₀, φ₁, ν, comm, zero, hd⟩ :=
    linearFormsDualExact h I I' W W' Wq d d' f dq rq hAL1 w hEx hSheafI hSheafI'
  exact kont sourceA sourceB targetA targetB AK eA' eB' eA eB eK hAdd δ' δ φ₀ φ₁ ν comm zero hd

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
