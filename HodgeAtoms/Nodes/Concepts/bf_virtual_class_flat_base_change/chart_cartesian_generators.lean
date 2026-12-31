module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.conormal_theta

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

theorem chartPullback_eq_of_cartesian_generators
    {U P U' P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
    {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion i'] (sq : IsPullback i' h r i)
    {M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))}
    {M' : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack U').toSchPseudofunctor))}
    (model : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U M)
    (model' : uliftModulePresheaf.{u + 1} U'.ringCatSheaf.obj
      ((Scheme.Modules.pullback i').obj i'.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U' M')
    (θ : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≅
      (Scheme.Modules.pullback i').obj i'.ker.sheaf)
    (hθ : θ.hom = (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
      conormalCartesianMap sq ≫ i'.conormalObjIsoPullbackKer.hom)
    (model'' : uliftModulePresheaf.{u + 1} U'.ringCatSheaf.obj
      ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf)).val ≅
        schemeEtaleZariskiModulePresheaf U' M')
    (hmodel'' : ∀ (W : U'.Opens) (s : ((Scheme.Modules.pullback h).obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf)).val.obj (op W)),
      model''.hom.app (op W) (ULift.up s) = model'.hom.app (op W) (ULift.up (θ.hom.val.app (op W) s)))
    (k : (moduleDirectImage (etaleZariskiRingedToposMorphism U)).obj M ⟶
      (moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} h)).obj
        ((moduleDirectImage (etaleZariskiRingedToposMorphism U')).obj M'))
    (hk : ∀ (V : P.Opens) (x : Γ(i.ker.sheaf, V)) (x' : Γ(i'.ker.sheaf, r ⁻¹ᵁ V)),
      Scheme.Modules.Hom.app i'.ker.sheafι (r ⁻¹ᵁ V) x' =
        r.app V (Scheme.Modules.Hom.app i.ker.sheafι V x) →
      HEq (model'.hom.app (op (i' ⁻¹ᵁ (r ⁻¹ᵁ V))) (ULift.up (i'.pullbackSections i'.ker.sheaf (r ⁻¹ᵁ V) x')))
        (k.val.app (op (AsSmall.equiv.functor.obj (i ⁻¹ᵁ V)))
          (model.hom.app (op (i ⁻¹ᵁ V)) (ULift.up (i.pullbackSections i.ker.sheaf V x))))) :
    ∀ (W : U.Opens) (s : ((Scheme.Modules.pullback i).obj i.ker.sheaf).val.obj (op W)),
      model''.hom.app (op (h ⁻¹ᵁ W)) (ULift.up (h.pullbackSections ((Scheme.Modules.pullback i).obj i.ker.sheaf) W s)) =
      k.val.app (op (AsSmall.equiv.functor.obj W)) (model.hom.app (op W) (ULift.up s)) := by
  apply chartPullback_eq_of_generators i h i.ker.sheaf model model'' k
  intro V x
  obtain ⟨x', hx', hcart⟩ := conormalPullbackKer_app_sections_cart sq θ hθ V x
  have hv : h ⁻¹ᵁ (i ⁻¹ᵁ V) = i' ⁻¹ᵁ (r ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq.w]
  have ha := hcart _ le_rfl hv.le
  simp only [Scheme.Hom.pullbackSectionsLE_self] at ha
  erw [Scheme.Hom.pullbackSectionsLE_self i] at ha
  have hb (W : U'.Opens) (e : W = i' ⁻¹ᵁ (r ⁻¹ᵁ V)) :
      HEq (model'.hom.app (op W) (ULift.up (i'.pullbackSectionsLE i'.ker.sheaf (r ⁻¹ᵁ V) W e.le x')))
        (model'.hom.app (op (i' ⁻¹ᵁ (r ⁻¹ᵁ V))) (ULift.up (i'.pullbackSections i'.ker.sheaf (r ⁻¹ᵁ V) x'))) := by
    subst W
    rw [Scheme.Hom.pullbackSectionsLE_self]
  have hh := hk V x x' (by rw [Scheme.Hom.app_eq_appLE]; exact hx')
  refine (hmodel'' _ _).trans ?_
  exact (congrArg (fun z => model'.hom.app (op (h ⁻¹ᵁ (i ⁻¹ᵁ V))) (ULift.up z)) ha).trans
    (eq_of_heq ((hb _ hv).trans hh))

end HodgeAtoms.Stack
