module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_flat.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_base_change_pasting
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
universe u

set_option quotPrecheck false
local notation "Cell(" A "," B ";" a "," b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "R[" A "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor A)

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
/-- Restrict the conormal map to a second square. If the outer endpoints are schemes,
the two comparison cells suffice to identify the composite with the outer map. -/
theorem traceKernel_conormal_restrict {T S : Scheme.{u}} {F X U V : StackInGroupoids.{u}}
    (hT : IsDeligneMumford (schemeStack T)) (hS : IsDeligneMumford (schemeStack S))
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hU : IsDeligneMumford U) (hV : IsDeligneMumford V)
    (i : StackInGroupoids.Hom (schemeStack T) (schemeStack S))
    (f : StackInGroupoids.Hom X (schemeStack S))
    (g : StackInGroupoids.Hom F (schemeStack T)) (j : StackInGroupoids.Hom F X)
    (f' : StackInGroupoids.Hom V X) (g' : StackInGroupoids.Hom U F)
    (k : StackInGroupoids.Hom U V)
    (c : Cell(F, schemeStack S; g.vcomp i, j.vcomp f))
    (d : Cell(U, X; g'.vcomp j, k.vcomp f'))
    (a : StackInGroupoids.Hom U (schemeStack T))
    (b : StackInGroupoids.Hom V (schemeStack S))
    (e : Cell(U, schemeStack S; a.vcomp i, k.vcomp b))
    (p : Cell(U, schemeStack T; a, g'.vcomp g))
    (q : Cell(V, schemeStack S; b, f'.vcomp f)) :
    let G := modulePullback (R[schemeStack T]) (R[F]) (inducedEtaleRingedToposMorphism g hT hF)
    let H := modulePullback (R[F]) (R[U]) (inducedEtaleRingedToposMorphism g' hF hU)
    let A := modulePullback (R[schemeStack T]) (R[U]) (inducedEtaleRingedToposMorphism a hT hU)
    let N := cotangentKernelInQuotientRing.{u+1} (inducedEtaleRingedToposMorphism i hS hT).structureMap
    let M := cotangentKernelInQuotientRing.{u+1} (inducedEtaleRingedToposMorphism j hX hF).structureMap
    let L := cotangentKernelInQuotientRing.{u+1} (inducedEtaleRingedToposMorphism k hV hU).structureMap
    ∀ (θ : G.obj N ⟶ M) (ω : A.obj N ⟶ L),
    HEq θ (dmConormalBaseChange hT hS hF hX i f g j c) →
    HEq ω (dmConormalBaseChange hT hS hU hV i b a k e) →
    ∃ ψ : H.obj M ⟶ L, HEq ψ (dmConormalBaseChange hF hX hU hV j f' g' k d) ∧
      (etaleModuleTwoIso p hT hU).hom.app N ≫ (etaleModuleCompIso g g' hT hF hU).hom.app N ≫
        H.map θ ≫ ψ = ω := by
  have ha := hom_schemeStack_eq_of_iso (X := U) (S := T) p
  have hb := hom_schemeStack_eq_of_iso (X := V) (S := S) q
  subst a b
  rw [iso_to_schemeStack_eq (S := U) (T := T) p (Iso.refl _),
    iso_to_schemeStack_eq (S := U) (T := S) e (pasteSquareCells c d)]
  intro G H A N M L θ ω hθ hω
  refine ⟨dmConormalBaseChange hF hX hU hV j f' g' k d, HEq.rfl, ?_⟩
  rw [etaleModuleTwoIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  have hh := eq_of_heq hθ
  have hw := eq_of_heq hω
  subst θ ω
  have hc := dmConormalBaseChange_comp hT hS hF hX hU hV i f g j f' g' k c d
  rw [dmModulePullbackComp_eq_etaleModuleCompIso] at hc
  exact hc

end HodgeAtoms.Stack
