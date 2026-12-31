module

public meta import HodgeAtoms.Blueprint.Attr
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

/-- The comparison of the universal section differentials at a test point with those of a chart
whose total scheme maps to the universal family by a Cartesian square. -/
def pointSectionIso {z : X.toSchPseudofunctor.CoGrothendieck}
    {v : U.toSchPseudofunctor.CoGrothendieck}
    (μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ v) (p : v.base ⟶ z.base)
    (s : z.base ⟶ v.base) (hs : μ.base = s)
    (cart : IsTwoCartesian (projectiveBundlePoint v) (S[p]) π (projectiveBundlePoint z)) :
    pointSectionChartIso hX z (stackSectionCotangentModule hX hU π σ) p s :=
  (dmModulePullback (projectiveBundlePoint z) hX (D[z.base])).mapIso
      (eqToIso (stackSectionCotangentModule_eq hX hU π σ)) ≪≫
    ((dmModulePullbackComp (projectiveBundlePoint z) σ (D[z.base]) hX hU).app Ω[π, hX, hU] ≪≫
      (etalePullbackTwoIso hU (D[z.base]) (pointMarkCell σ μ)).app Ω[π, hX, hU] ≪≫
      (dmModulePullbackComp (S[μ.base]) (projectiveBundlePoint v)
        (D[z.base]) (D[v.base]) hU).symm.app Ω[π, hX, hU] ≪≫
      (dmModulePullback (S[μ.base]) (D[v.base]) (D[z.base])).mapIso
        (cartesianDifferentialIso hX hU (D[z.base]) (D[v.base]) π (S[p])
          (projectiveBundlePoint z) (projectiveBundlePoint v) cart)) ≪≫
    eqToIso ((stackSectionCotangentModule_eq (D[z.base]) (D[v.base]) (S[p]) (S[μ.base])).symm.trans
      (congrArg (fun k => stackSectionCotangentModule (D[z.base]) (D[v.base]) (S[p]) (S[k])) hs))

theorem pointSectionIso_hom {z : X.toSchPseudofunctor.CoGrothendieck}
    {v : U.toSchPseudofunctor.CoGrothendieck}
    (μ : (Pseudofunctor.CoGrothendieck.map σ).obj z ⟶ v) (p : v.base ⟶ z.base)
    (s : z.base ⟶ v.base) (hs : μ.base = s)
    (cart : IsTwoCartesian (projectiveBundlePoint v) (S[p]) π (projectiveBundlePoint z)) :
    (pointSectionIso hX hU π σ μ p s hs cart).hom =
      (dmModulePullback (projectiveBundlePoint z) hX (D[z.base])).map
          (eqToHom (stackSectionCotangentModule_eq hX hU π σ)) ≫
        pointSectionMap σ hX hU π μ p (cartesianDifferentialIso hX hU (D[z.base]) (D[v.base]) π
          (S[p]) (projectiveBundlePoint z) (projectiveBundlePoint v) cart).hom ≫
        eqToHom ((stackSectionCotangentModule_eq (D[z.base]) (D[v.base]) (S[p])
          (S[μ.base])).symm.trans (congrArg (fun k =>
            stackSectionCotangentModule (D[z.base]) (D[v.base]) (S[p]) (S[k])) hs)) := by
  rw [pointSectionMap_def, squarePullbackMap_def]
  rfl

/-- The equality transports around a commuting square of functors. -/
private theorem transport_square {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F F' : C ⥤ D} (hF : F' = F) {W : E ⥤ C} {V : E ⥤ D} {J J₀ : E} (hJ : J = J₀)
    (dpp : ∀ M : E, F.obj (W.obj M) ⟶ V.obj M) {B Q : D} {B' Q' : C} (hQ : B = Q) (hQ' : B' = Q')
    (ez : V.obj J₀ ⟶ B) (ew : W.obj J₀ ⟶ B') (T : F.obj B' ⟶ B)
    (k : dpp J₀ ≫ ez = F.map ew ≫ T) (h₁ : F'.obj (W.obj J) = F.obj (W.obj J))
    (h₂ : F'.obj Q' = F.obj B') :
    eqToHom h₁ ≫ dpp J ≫ V.map (eqToHom hJ) ≫ ez ≫ eqToHom hQ =
      F'.map (W.map (eqToHom hJ) ≫ ew ≫ eqToHom hQ') ≫ eqToHom h₂ ≫ T ≫ eqToHom hQ := by
  subst hF hJ hQ hQ'
  simpa using k

/-- The map of a commuting square, written with the equality of the two composites. -/
theorem squarePullbackMap_eqToIso {A B V W : StackInGroupoids.{0}}
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B) (hV : IsDeligneMumford V)
    (hW : IsDeligneMumford W) (f : StackInGroupoids.Hom A B) (r : StackInGroupoids.Hom B W)
    (s : StackInGroupoids.Hom A V) (g : StackInGroupoids.Hom V W) (hm : f.vcomp r = s.vcomp g)
    {M : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing W.toSchPseudofunctor))}
    {N : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing V.toSchPseudofunctor))}
    (d : (dmModulePullback g hW hV).obj M ⟶ N) :
    squarePullbackMap hB hW hA hV r g f s (eqToIso hm) d =
      (dmModulePullbackComp f r hA hB hW).hom.app M ≫
        (dmModulePullbackCongr hW hA hm).hom.app M ≫
        (dmModulePullbackComp s g hA hV hW).inv.app M ≫
        (dmModulePullback s hV hA).map d :=
  (squarePullbackMap_def hB hW hA hV r g f s (eqToIso hm) d).trans
    (congrArg (fun k => (dmModulePullbackComp f r hA hB hW).hom.app M ≫ k ≫
        (dmModulePullbackComp s g hA hV hW).inv.app M ≫ (dmModulePullback s hV hA).map d)
      ((RestrictedModule.etalePullbackTwoIso_eqc hW hA hm M).trans
        (dmModulePullbackCongr_hom_app hW hA hm M).symm))

/-- The comparisons at two test points are intertwined by the square map of the charts, for any
functor equal to the pullback along the map of test schemes. -/
theorem pointSectionIso_square {z w : X.toSchPseudofunctor.CoGrothendieck}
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
        (etalePullbackTwoIso hX (D[z.base]) (projectiveBundlePointIso t).symm).hom.app
          (stackSectionCotangentModule hX hU π σ)) ≫
        (pointSectionIso hX hU π σ μ p μ.base rfl cart).hom =
      F'.map (pointSectionIso hX hU π σ μ' p' μ'.base rfl cart').hom ≫ eqToHom h₂ ≫
        squarePullbackMap (D[w.base]) (D[v'.base]) (D[z.base]) (D[v.base]) (S[μ'.base])
          (S[a.base]) (S[t.base]) (S[μ.base]) (eqToIso hm) dφ ≫
        eqToHom (stackSectionCotangentModule_eq (D[z.base]) (D[v.base]) (S[p])
          (S[μ.base])).symm := by
  obtain ⟨cell⟩ := cart.twoCell
  have k := pointSectionMap_natural σ hX hU π t μ μ' a h hm p p' cell
    (cartesianDifferentialIso_spec hX hU (D[z.base]) (D[v.base]) π (S[p])
      (projectiveBundlePoint z) (projectiveBundlePoint v) cart)
    (cartesianDifferentialIso_spec hX hU (D[w.base]) (D[v'.base]) π (S[p'])
      (projectiveBundlePoint w) (projectiveBundlePoint v') cart') hdφ
  rw [pointSectionIso_hom, pointSectionIso_hom]
  exact transport_square hF (W := dmModulePullback (projectiveBundlePoint w) hX (D[w.base]))
    (V := dmModulePullback (projectiveBundlePoint z) hX (D[z.base]))
    (stackSectionCotangentModule_eq hX hU π σ)
    (fun M => (dmModulePullbackComp (S[t.base]) (projectiveBundlePoint w) (D[z.base])
        (D[w.base]) hX).hom.app M ≫
      (etalePullbackTwoIso hX (D[z.base]) (projectiveBundlePointIso t).symm).hom.app M)
    (stackSectionCotangentModule_eq (D[z.base]) (D[v.base]) (S[p]) (S[μ.base])).symm
    (stackSectionCotangentModule_eq (D[w.base]) (D[v'.base]) (S[p']) (S[μ'.base])).symm
    _ _ _ ((Category.assoc _ _ _).trans k) h₁ h₂

end HodgeAtoms.Stack
