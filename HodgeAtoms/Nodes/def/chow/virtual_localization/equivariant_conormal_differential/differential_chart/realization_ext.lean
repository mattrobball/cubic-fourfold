module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.local_span

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
universe u
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Pullbacks of global sections spanning on every affine test determine a morphism
out of the étale realization. -/
theorem etaleRealization_ext_of_affine_span {X : AlgSpace.{u}} {Z : Scheme.{u}}
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (M : Z.Modules) (hM : M.IsQuasicoherent)
    {N : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩}
    (f f' : etaleModuleRealization X Z g M hM ⟶ N)
    {I : Type u} (s : I → Γ(M, ⊤))
    (hs : ∀ (A : Scheme.{u}) [IsAffine A] (q : A ⟶ Z),
      Submodule.span Γ(A, ⊤) (Set.range fun i =>
        (show Γ((Scheme.Modules.pullback q).obj M, ⊤) from q.pullbackSections M ⊤ (s i))) = ⊤)
    (he : ∀ (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => B.object))
        (i : I), let q := schemeChartToBase T (ofPresheafHom g.hom)
        f.val.app (op T) (ULift.up (q.pullbackSections M ⊤ (s i))) =
          f'.val.app (op T) (ULift.up (q.pullbackSections M ⊤ (s i)))) :
    f = f' := by
  let L := etaleModuleRealization X Z g M hM
  apply SheafOfModules.Hom.ext
  apply PresheafOfModules.Hom.ext
  funext U
  obtain ⟨T⟩ := U
  apply ModuleCat.hom_ext
  ext m
  obtain ⟨S, hS, hfac⟩ := etaleRealization_local_span g M hM s hs T m
  refine N.isSheaf.isSeparated T S hS _ _ (fun V a ha => ?_)
  refine (PresheafOfModules.naturality_apply f.val a.op m).symm.trans
    (Eq.trans ?_ (PresheafOfModules.naturality_apply f'.val a.op m))
  have hz := hfac a ha
  change f.val.app (op V) (L.val.map a.op m) = f'.val.app (op V) (L.val.map a.op m)
  generalize L.val.map a.op m = z at hz ⊢
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact he V i
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul r x _ hx =>
    exact ((f.val.app (op V)).hom.map_smul r x).trans
      ((congrArg (r • ·) hx).trans ((f'.val.app (op V)).hom.map_smul r x).symm)

end HodgeAtoms
