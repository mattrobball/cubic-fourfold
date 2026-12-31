module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_frame_of_trivialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_dual_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.realization_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.realization_ev_pairing_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_dual_scheme_pairing

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {site : @StackBigFlatSite S F (fun T => hF (op T))}

/-- Over a slice object on which a finite locally free sheaf on a chart is trivialized, the
realized evaluation pairing takes the `k`-th section of the dual basis and the `l`-th section
of the basis to `1` if `k = l` and to `0` otherwise. -/
theorem thetaTrivBasisSection_pairing
    (Z : thetaCharts (F := F)) (M : FiniteLocallyFreeSheaf (thetaV Z))
    {U' : AsSmall.{1} F.CoGrothendieck}
    (c : U' ⟶ (thetaQ (F := F)).obj Z)
    (n : ℕ)
    (e0 : (FiniteLocallyFreeSheaf.pullback
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map c).left)).obj M ≅
      FiniteLocallyFreeSheaf.free
        ((((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).obj U').left) (Fin n))
    (k l : Fin n) :
    ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf (thetaRFl (site := site) Z)))
          ((thetaPFl (site := site) Z).obj (FiniteLocallyFreeSheaf.dual M))
          ((thetaPFl (site := site) Z).obj M)) ≫
        (SheafOfModules.forget (ringCatSheaf (thetaRFl (site := site) Z))).map
          (realizationEvPairing F site ((thetaQ (F := F)).obj Z) M)).app (op (Over.mk c))
      (thetaTrivBasisSection (site := site) Z (FiniteLocallyFreeSheaf.dual M) c n
          (dualTrivOfIso _ M n e0) k ⊗ₜ
        thetaTrivBasisSection (site := site) Z M c n e0 l) =
      (if k = l then 1 else 0 : (thetaRFl (site := site) Z).obj.obj (op (Over.mk c))) := by
  let Q := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
    Pseudofunctor.CoGrothendieck.forget F
  let U := (thetaQ (F := F)).obj Z
  let W' : Scheme.{0} := (Q.obj U').left
  let f : W' ⟶ thetaV Z := (Q.map c).left
  let r := flatSlice_vectorModuleRealizationBundle F site U
  let B : (Over U)ᵒᵖ := op (Over.mk c)
  let sD := thetaTrivBasisSection (site := site) Z (FiniteLocallyFreeSheaf.dual M) c n
    (dualTrivOfIso f M n e0) k
  let sM := thetaTrivBasisSection (site := site) Z M c n e0 l
  apply (ConcreteCategory.bijective_of_isIso (r.ringIso.hom.app B)).injective
  apply ULift.down_injective
  let Φ : Γ((Scheme.Modules.pullback f).obj (FiniteLocallyFreeSheaf.dual M).obj, ⊤) →
      Γ((Scheme.Modules.pullback f).obj M.obj, ⊤) → Γ(W', ⊤) := fun x y =>
    (Scheme.Modules.pullbackObjUnitIso f).hom.app ⊤
      (((Scheme.Modules.pullback f).map
        ((β_ ((ihom M.obj).obj (𝟙_ (thetaV Z).Modules)) M.obj).hom ≫
          (ihom.ev M.obj).app (𝟙_ (thetaV Z).Modules))).app ⊤
        (((Functor.LaxMonoidal.μ (Scheme.Modules.pullback f)
            (FiniteLocallyFreeSheaf.dual M).obj M.obj).app ⊤)
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : W'.Opens)) _ _).hom
            (x ⊗ₜ y))))
  have hx := congrArg ULift.down (thetaTrivBasisSection_comparison (site := site) Z
    (FiniteLocallyFreeSheaf.dual M) c n (dualTrivOfIso f M n e0) k)
  have hy := congrArg ULift.down (thetaTrivBasisSection_comparison (site := site) Z M c n e0 l)
  refine (realizationEvPairing_eval_tmul F site U M B sD sM).trans ?_
  refine (congrArg₂ Φ hx hy).trans ?_
  refine (pullback_evSym_basis_delta f M n e0 k l).trans ?_
  split_ifs with hkl
  · exact (congrArg ULift.down (map_one (r.ringIso.hom.app B).hom)).symm
  · exact (congrArg ULift.down (map_zero (r.ringIso.hom.app B).hom)).symm

end HodgeAtoms.Stack
