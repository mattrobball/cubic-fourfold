module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.reflect_test.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.kernel_sections
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
import StacksFrontier.AlgebraicGeometry.Topologies.CartesianFlatAffineSiteWeakSerre
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.LocalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

private theorem coneSpecialization_testSections {W : StackInGroupoids.{0}}
    (U A Q : StackFiniteLocallyFreeModule W)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier)
    (x : W.toSchPseudofunctor.CoGrothendieck)
    (w : (stackFiniteLocallyFree_pullbackHom j x).hom ≫
      (stackFiniteLocallyFree_pullbackHom p x).hom = 0)
    (hs : (ShortComplex.mk _ _ w).ShortExact) :
    Function.Injective (j.val.app (op x)) ∧
    Function.Exact (j.val.app (op x)) (p.val.app (op x)) ∧
    (IsAffine x.base → Function.Surjective (p.val.app (op x))) := by
  let B := Scheme.Modules.pullback (𝟙 x.base)
  let f := B.map (stackFiniteLocallyFree_pullbackHom j x).hom
  let g := B.map (stackFiniteLocallyFree_pullbackHom p x).hom
  let C := ShortComplex.mk _ _ w
  have hc : (C.map B).ShortExact :=
    ShortComplex.shortExact_of_iso (C.mapNatIso (Scheme.Modules.pullbackId x.base)).symm
      (show (C.map (𝟭 _)).ShortExact from hs)
  have : Mono f := hc.mono_f
  have : Epi g := hc.epi_g
  have hi : Function.Injective (f.app ⊤) :=
    Stacks.SheafOfModules.injective_app_of_mono f (op ⊤)
  have he : Function.Exact (f.app ⊤) (g.app ⊤) :=
    Stacks.SheafOfModules.exact_app_of_isLimit hc.fIsKernel (op ⊤)
  let e (M : StackFiniteLocallyFreeModule W) :
      Γ(B.obj (M.pullback x).obj, ⊤) → M.carrier.val.obj (op x) :=
    (M.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
  have eb (M) : Function.Bijective (e M) := by
    let a := (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 x)))).mapIso (M.pullbackIso x)
    exact ConcreteCategory.bijective_of_isIso a.inv
  have nat {M N : StackFiniteLocallyFreeModule W} (l : M.carrier ⟶ N.carrier)
      (s : Γ(B.obj (M.pullback x).obj, ⊤)) :
      e N ((B.map (stackFiniteLocallyFree_pullbackHom l x).hom).app ⊤ s) =
        l.val.app (op x) (e M s) := by
    have hh := stackFiniteLocallyFree_pullbackHom_arrowApp l (𝟙 x) s
    let a := (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 x)))).mapIso (N.pullbackIso x)
    exact (congrArg (e N) hh).trans (ConcreteCategory.congr_hom a.hom_inv_id _)
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨s,rfl⟩ := (eb U).2 u
    obtain ⟨t,rfl⟩ := (eb U).2 v
    exact congrArg (e U) (hi ((eb A).1 ((nat j s).trans (huv.trans (nat j t).symm))))
  · intro a
    obtain ⟨s,rfl⟩ := (eb A).2 a
    have ez : e Q 0 = 0 := map_zero ((Q.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))).hom
    constructor
    · intro ha
      obtain ⟨u,hu⟩ := (he s).mp ((eb Q).1 ((nat p s).trans (ha.trans ez.symm)))
      exact ⟨e U u, (nat j u).symm.trans (congrArg (e A) hu)⟩
    · rintro ⟨u,hu⟩
      obtain ⟨t,rfl⟩ := (eb U).2 u
      have ht := (he s).mpr ⟨t,(eb A).1 ((nat j t).trans hu)⟩
      exact (nat p s).symm.trans ((congrArg (e Q) ht).trans ez)
  · intro ha q
    have : (A.pullback x).obj.IsLocallyFree := (A.pullback x).property.1
    have : (Q.pullback x).obj.IsLocallyFree := (Q.pullback x).property.1
    obtain ⟨v,rfl⟩ := (eb Q).2 q
    obtain ⟨s,hs'⟩ := Stacks.AlgebraicGeometry.surjective_app_of_epi_of_isAffineOpen g
      (isAffineOpen_top _) v
    exact ⟨e A s,(nat p s).symm.trans (congrArg (e Q) hs')⟩

/-- Étale short exactness of Cartesian bundles identifies the kernel on the big
flat site and gives a surjection on sections over every affine test scheme. -/
theorem coneSpecialization_reflectExact {k : Type} [Field k]
    {W : StackOver (Spec (CommRingCat.of k))} (hW : IsSeparatedDMFiniteType W)
    (U A Q : StackFiniteLocallyFreeModule W.X)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier) (h : j ≫ p = 0)
    (z : stackFiniteLocallyFree_toEtaleMap j ≫ stackFiniteLocallyFree_toEtaleMap p = 0)
    (hs : (ShortComplex.mk _ _ z).ShortExact) :
    Nonempty (IsLimit (KernelFork.ofι j h)) ∧
    ∀ x : W.X.toSchPseudofunctor.CoGrothendieck, IsAffine x.base →
      Function.Surjective (p.val.app (op x)) := by
  have H (x : W.X.toSchPseudofunctor.CoGrothendieck) :=
    (coneSpecialization_testExact W hW.1 U A Q j p h z hs x).elim
      (fun w hw => coneSpecialization_testSections U A Q j p x w hw)
  exact ⟨coneSpecialization_kernelOfSections U A Q j p h
    (fun x => (H x.unop).1) (fun x => (H x.unop).2.1), fun x => (H x).2.2⟩
end HodgeAtoms
