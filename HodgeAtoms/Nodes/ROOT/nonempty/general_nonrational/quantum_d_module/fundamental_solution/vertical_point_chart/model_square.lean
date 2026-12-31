module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.model_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_section_models.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_differential
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_comp.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_unit_face
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public noncomputable section
open Opposite CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.Concepts
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "D[" A "]" => schemeStack_isDeligneMumford A
local notation "S[" f "]" => schemeStackMap f
set_option quotPrecheck false in
local notation "Ω[" p ", " b ", " x "]" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism p b x).structureMap).1

variable {X U : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
  (π : StackInGroupoids.Hom U X) (σ : StackInGroupoids.Hom X U)

/-- Pullback of modules along an inverse 2-isomorphism is the inverse comparison. -/
theorem etalePullbackTwoIso_symm_hom_app {A B : StackInGroupoids.{0}} (hA : IsDeligneMumford A)
    (hB : IsDeligneMumford B) {f g : B.toSchPseudofunctor ⟶ A.toSchPseudofunctor} (α : f ≅ g)
    (M : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing A.toSchPseudofunctor))) :
    (etalePullbackTwoIso hA hB α.symm).hom.app M = (etalePullbackTwoIso hA hB α).inv.app M := by
  have h₀ := etalePullbackTwoIso_trans hA hB α α.symm
  have h₁ := etalePullbackTwoIso_trans hA hB (α ≪≫ α.symm) α
  rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl] at h₁
  have k₀ := congrArg (fun e => e.hom.app M) h₀
  have k₁ := congrArg (fun e => e.hom.app M) h₁
  simp only [Iso.trans_hom, NatTrans.comp_app] at k₀ k₁
  have k₂ : (etalePullbackTwoIso hA hB (α ≪≫ α.symm)).hom.app M = 𝟙 _ :=
    (cancel_mono ((etalePullbackTwoIso hA hB α).hom.app M)).1
      (k₁.symm.trans (Category.id_comp _).symm)
  rw [k₂] at k₀
  rw [← cancel_epi ((etalePullbackTwoIso hA hB α).hom.app M), ← k₀, Iso.hom_inv_id_app]

/-- The comparisons at two test points and the comparison of pullbacks along the square of base
maps, for any functor equal to the pullback along the map of test schemes. -/
theorem pointSectionIso_square_app {z w : X.toSchPseudofunctor.CoGrothendieck}
    {v v' : U.toSchPseudofunctor.CoGrothendieck} (t : z ⟶ w)
    (μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ v)
    (μ' : (Pseudofunctor.CoGrothendieck.map σ).obj w ⟶ v') (a : v ⟶ v')
    (h : μ ≫ a = (Pseudofunctor.CoGrothendieck.map σ).map t ≫ μ')
    (p : v.base ⟶ z.base) (p' : v'.base ⟶ w.base)
    (cart : IsTwoCartesian (projectiveBundlePoint v) (S[p]) π (projectiveBundlePoint z))
    (cart' : IsTwoCartesian (projectiveBundlePoint v') (S[p']) π (projectiveBundlePoint w))
    (hm : (S[t.base]).vcomp (S[μ'.base]) = (S[μ.base]).vcomp (S[a.base]))
    (dφ : (dmModulePullback (S[a.base]) (D[v'.base]) (D[v.base])).obj
      Ω[S[p'], D[w.base], D[v'.base]] ⟶ Ω[S[p], D[z.base], D[v.base]])
    (hdφ : DmRelativeDifferentialOnSections (D[w.base]) (D[v'.base]) (D[z.base]) (D[v.base])
      (S[p']) (S[p]) (S[a.base]) dφ)
    {F' : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack w.base).toSchPseudofunctor)) ⥤
      SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack z.base).toSchPseudofunctor))}
    (hF : F' = dmModulePullback (S[t.base]) (D[w.base]) (D[z.base]))
    (h₁ : F'.obj ((dmModulePullback (projectiveBundlePoint w) hX (D[w.base])).obj
        (stackSectionCotangentModule hX hU π σ)) =
      (dmModulePullback (S[t.base]) (D[w.base]) (D[z.base])).obj
        ((dmModulePullback (projectiveBundlePoint w) hX (D[w.base])).obj
          (stackSectionCotangentModule hX hU π σ)))
    (h₂ : F'.obj (stackSectionCotangentModule (D[w.base]) (D[v'.base]) (S[p']) (S[μ'.base])) =
      (dmModulePullback (S[t.base]) (D[w.base]) (D[z.base])).obj
        ((dmModulePullback (S[μ'.base]) (D[v'.base]) (D[w.base])).obj
          Ω[S[p'], D[w.base], D[v'.base]])) :
    eqToHom h₁ ≫ ((dmModulePullbackComp (S[t.base]) (projectiveBundlePoint w) (D[z.base])
          (D[w.base]) hX).hom.app (stackSectionCotangentModule hX hU π σ) ≫
        (etalePullbackTwoIso hX (D[z.base]) (projectiveBundlePointIso t)).inv.app
          (stackSectionCotangentModule hX hU π σ)) ≫
        (pointSectionIso hX hU π σ μ p μ.base rfl cart).hom =
      F'.map (pointSectionIso hX hU π σ μ' p' μ'.base rfl cart').hom ≫ eqToHom h₂ ≫
        (dmModulePullbackComp (S[t.base]) (S[μ'.base]) (D[z.base]) (D[w.base]) (D[v'.base])).hom.app
            Ω[S[p'], D[w.base], D[v'.base]] ≫
          (dmModulePullbackCongr (D[v'.base]) (D[z.base]) hm).hom.app
              Ω[S[p'], D[w.base], D[v'.base]] ≫
            (dmModulePullbackComp (S[μ.base]) (S[a.base]) (D[z.base]) (D[v.base])
                (D[v'.base])).inv.app Ω[S[p'], D[w.base], D[v'.base]] ≫
              (dmModulePullback (S[μ.base]) (D[v.base]) (D[z.base])).map dφ ≫
        eqToHom (stackSectionCotangentModule_eq (D[z.base]) (D[v.base]) (S[p])
          (S[μ.base])).symm := by
  have k := pointSectionIso_square hX hU π σ t μ μ' a h p p' cart cart' hm dφ hdφ hF h₁ h₂
  rw [etalePullbackTwoIso_symm_hom_app, squarePullbackMap_eqToIso] at k
  simpa only [Category.assoc] using k

/-- The comparisons at two test points, for any two maps given by the comparisons of pullbacks. -/
theorem pointSectionIso_square_of_eq {z w : X.toSchPseudofunctor.CoGrothendieck}
    {v v' : U.toSchPseudofunctor.CoGrothendieck} (t : z ⟶ w)
    (μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ v)
    (μ' : (Pseudofunctor.CoGrothendieck.map σ).obj w ⟶ v') (a : v ⟶ v')
    (h : μ ≫ a = (Pseudofunctor.CoGrothendieck.map σ).map t ≫ μ')
    (p : v.base ⟶ z.base) (p' : v'.base ⟶ w.base)
    (cart : IsTwoCartesian (projectiveBundlePoint v) (S[p]) π (projectiveBundlePoint z))
    (cart' : IsTwoCartesian (projectiveBundlePoint v') (S[p']) π (projectiveBundlePoint w))
    (hm : (S[t.base]).vcomp (S[μ'.base]) = (S[μ.base]).vcomp (S[a.base]))
    (dφ : (dmModulePullback (S[a.base]) (D[v'.base]) (D[v.base])).obj
      Ω[S[p'], D[w.base], D[v'.base]] ⟶ Ω[S[p], D[z.base], D[v.base]])
    (hdφ : DmRelativeDifferentialOnSections (D[w.base]) (D[v'.base]) (D[z.base]) (D[v.base])
      (S[p']) (S[p]) (S[a.base]) dφ)
    {F' : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack w.base).toSchPseudofunctor)) ⥤
      SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack z.base).toSchPseudofunctor))}
    (hF : F' = dmModulePullback (S[t.base]) (D[w.base]) (D[z.base]))
    (h₁ : F'.obj ((dmModulePullback (projectiveBundlePoint w) hX (D[w.base])).obj
        (stackSectionCotangentModule hX hU π σ)) =
      (dmModulePullback (S[t.base]) (D[w.base]) (D[z.base])).obj
        ((dmModulePullback (projectiveBundlePoint w) hX (D[w.base])).obj
          (stackSectionCotangentModule hX hU π σ)))
    (h₂ : F'.obj (stackSectionCotangentModule (D[w.base]) (D[v'.base]) (S[p']) (S[μ'.base])) =
      (dmModulePullback (S[t.base]) (D[w.base]) (D[z.base])).obj
        ((dmModulePullback (S[μ'.base]) (D[v'.base]) (D[w.base])).obj
          Ω[S[p'], D[w.base], D[v'.base]]))
    {q : F'.obj ((dmModulePullback (projectiveBundlePoint w) hX (D[w.base])).obj
        (stackSectionCotangentModule hX hU π σ)) ⟶
      (dmModulePullback (projectiveBundlePoint z) hX (D[z.base])).obj
        (stackSectionCotangentModule hX hU π σ)}
    (hq : q = eqToHom h₁ ≫ ((dmModulePullbackComp (S[t.base]) (projectiveBundlePoint w) (D[z.base])
          (D[w.base]) hX).hom.app (stackSectionCotangentModule hX hU π σ) ≫
        (etalePullbackTwoIso hX (D[z.base]) (projectiveBundlePointIso t)).inv.app
          (stackSectionCotangentModule hX hU π σ)))
    {r : F'.obj (stackSectionCotangentModule (D[w.base]) (D[v'.base]) (S[p']) (S[μ'.base])) ⟶
      stackSectionCotangentModule (D[z.base]) (D[v.base]) (S[p]) (S[μ.base])}
    (hr : r = eqToHom h₂ ≫
        (dmModulePullbackComp (S[t.base]) (S[μ'.base]) (D[z.base]) (D[w.base]) (D[v'.base])).hom.app
            Ω[S[p'], D[w.base], D[v'.base]] ≫
          (dmModulePullbackCongr (D[v'.base]) (D[z.base]) hm).hom.app
              Ω[S[p'], D[w.base], D[v'.base]] ≫
            (dmModulePullbackComp (S[μ.base]) (S[a.base]) (D[z.base]) (D[v.base])
                (D[v'.base])).inv.app Ω[S[p'], D[w.base], D[v'.base]] ≫
              (dmModulePullback (S[μ.base]) (D[v.base]) (D[z.base])).map dφ ≫
        eqToHom (stackSectionCotangentModule_eq (D[z.base]) (D[v.base]) (S[p])
          (S[μ.base])).symm) :
    q ≫ (pointSectionIso hX hU π σ μ p μ.base rfl cart).hom =
      F'.map (pointSectionIso hX hU π σ μ' p' μ'.base rfl cart').hom ≫ r := by
  rw [hq, hr, Category.assoc]
  exact pointSectionIso_square_app hX hU π σ t μ μ' a h p p' cart cart' hm dφ hdφ hF h₁ h₂

unseal dmModulePullback in
/-- The restriction comparison at an arrow of test points, with the equality of the two forms of
the pullback along its base. -/
theorem dmPointPullbackIso_eqToHom {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    {z w : Y.toSchPseudofunctor.CoGrothendieck} (a : z ⟶ w)
    (M : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y.toSchPseudofunctor))) :
    (dmPointPullbackIso hY a M).hom =
      eqToHom (Functor.congr_obj (dmModulePullback_def (S[a.base]) (D[w.base]) (D[z.base])).symm
          ((dmModulePullback (projectiveBundlePoint w) hY (D[w.base])).obj M)) ≫
        (dmModulePullbackComp (S[a.base]) (projectiveBundlePoint w) (D[z.base]) (D[w.base])
            hY).hom.app M ≫
          (etalePullbackTwoIso hY (D[z.base]) (projectiveBundlePointIso a)).inv.app M :=
  (dmPointPullbackIso_comp_eq hY a M).trans (Category.id_comp _).symm

end HodgeAtoms.Stack
