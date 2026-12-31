module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_pushout
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.SectionsComplete
import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.LocalSections
import StacksFrontier.AlgebraicGeometry.AmpleCurve.Basic
import StacksFrontier.AlgebraicGeometry.SectionsIso.Descent

public section
open AlgebraicGeometry CategoryTheory Limits Opposite HodgeAtoms.Stack
open scoped AlgebraicGeometry
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A commutative square of affine closed immersions compatible on graded points preserves all conormal section values. -/
theorem bigJFixed_cone_square_value {U P W R : Scheme.{0}} (i : U ⟶ P) (k : W ⟶ R)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion k]
    (h : IsAffineOpen (⊤ : P.Opens)) (t : IsAffineOpen (⊤ : R.Opens))
    (l : R ⟶ P) (p : W ⟶ U) (e : k ≫ l = p ≫ i) (T : Over W)
    (c : (Over.map p).obj T ⟶ Over.mk i.normalConeToBase) (d : T ⟶ Over.mk k.normalConeToBase) :
    let I := i.ker.ideal ⟨⊤,h⟩
    let L := k.ker.ideal ⟨⊤,t⟩
    ∀ (hl : I ≤ L.comap l.appTop.hom) (f : I.AssociatedGraded →+* Γ(T.left, ⊤))
      (g : L.AssociatedGraded →+* Γ(T.left, ⊤)),
    g.comp (Ideal.AssociatedGraded.map l.appTop.hom hl) = f →
    (∀ (x : ↥(I ^ 1)) (hx : (x : Γ(P, ⊤)) ∈ i.ker.sections ⊤),
      normalConeSectionValue i ((Over.map p).obj T) c (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
        (i.pullbackSections i.ker.sheaf ⊤ (i.ker.sectionMk x hx))) =
        f (Ideal.AssociatedGraded.mk I 1 x)) →
    (∀ (x : ↥(L ^ 1)) (hx : (x : Γ(R, ⊤)) ∈ k.ker.sections ⊤),
      normalConeSectionValue k T d (Scheme.Modules.Hom.app k.conormalObjIsoPullbackKer.inv ⊤
        (k.pullbackSections k.ker.sheaf ⊤ (k.ker.sectionMk x hx))) =
        g (Ideal.AssociatedGraded.mk L 1 x)) →
    ∀ w : Γ(i.conormal.obj, ⊤), normalConeSectionValue i ((Over.map p).obj T) c w =
      normalConeSectionValue k T d
        (Scheme.Modules.Hom.app (conormalSquareMap e) ⊤ (p.pullbackSections i.conormal.obj ⊤ w)) := by
  intro I L hl f g hfg hf hg w
  have : AlgebraicGeometry.IsAffine P :=
    Stacks.AlgebraicGeometry.isAffine_of_isAffineOpen_top P h
  have hqcF : (i.ker.sheaf).IsQuasicoherent := inferInstance
  have := hqcF
  have hqcF' : ((𝟭 P.Modules).obj i.ker.sheaf).IsQuasicoherent := hqcF
  have := hqcF'
  have hepi : Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app i.ker.sheaf) := by
    rw [← Stacks.Algebraization.idealQuotientPushforwardMap_π i.ker 1 i.ker.sheaf i
      (by rw [pow_one])]
    have := Stacks.Algebraization.isIso_idealQuotientPushforwardMap i.ker 1 i.ker.sheaf i
      (by rw [pow_one])
    exact epi_comp _ _
  have hqcPF : ((Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj i.ker.sheaf)).IsQuasicoherent := by
    have h1 := Stacks.Algebraization.idealPowerMultiple_isQuasicoherent i.ker 1 i.ker.sheaf
    have h2 : (Stacks.Algebraization.idealPowerQuotient i.ker 1 i.ker.sheaf).IsQuasicoherent :=
      Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel _
    exact (SheafOfModules.isQuasicoherent P.ringCatSheaf).prop_of_iso
      (Stacks.Algebraization.idealQuotientPushforwardIso i.ker 1 i.ker.sheaf i
        (by rw [pow_one])) h2
  have := hepi
  have := hqcPF
  have hqcPF' : ((Scheme.Modules.pullback i ⋙ Scheme.Modules.pushforward i).obj
      i.ker.sheaf).IsQuasicoherent := hqcPF
  have := hqcPF'
  have hsurj := Stacks.AlgebraicGeometry.surjective_app_of_epi_of_isAffineOpen
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app i.ker.sheaf)
    (U := (⊤ : P.Opens)) h
  obtain ⟨σ, hσ⟩ := hsurj (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤ w)
  have hwσ : Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
      (i.pullbackSections i.ker.sheaf ⊤ σ) = w := by
    rw [Scheme.Hom.pullbackSections_apply, hσ]
    have h2 := congrArg
      (fun φ : i.conormal.obj ⟶ i.conormal.obj => Scheme.Modules.Hom.app φ ⊤ w)
      (i.conormalObjIsoPullbackKer).hom_inv_id
    exact h2
  set xval : Γ(P, ⊤) := Scheme.Modules.Hom.app i.ker.sheafι ⊤ σ with hxvaldef
  have hxsect : xval ∈ i.ker.sections ⊤ := i.ker.sheafι_app_mem ⊤ σ
  have hxI : xval ∈ I := by
    have hm : Scheme.Modules.Hom.app i.ker.sheafι ⊤ σ ∈ i.ker.ideal ⟨⊤, h⟩ := by
      have hmem := i.ker.sheafι_app_mem (⊤ : P.Opens) σ
      rwa [i.ker.sections_eq_ideal ⟨⊤, h⟩] at hmem
    exact hm
  have hxI1 : xval ∈ I ^ 1 := by rwa [pow_one]
  set x : ↥(I ^ 1) := ⟨xval, hxI1⟩ with hxdef
  have hx : (x : Γ(P, ⊤)) ∈ i.ker.sections ⊤ := hxsect
  have hσmk : i.ker.sectionMk (x : Γ(P, ⊤)) hx = σ := i.ker.sectionMk_sheafι_app σ
  have hw : Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
      (i.pullbackSections i.ker.sheaf ⊤ (i.ker.sectionMk (x : Γ(P, ⊤)) hx)) = w := by
    rw [hσmk]; exact hwσ
  have hL := hf x hx
  rw [hw] at hL
  set x'val : Γ(R, ⊤) := l.appTop.hom xval with hx'valdef
  have hx'L : x'val ∈ L := hl hxI
  have hx'sect : x'val ∈ k.ker.sections ⊤ := by
    have hm : x'val ∈ k.ker.ideal ⟨⊤, t⟩ := hx'L
    rwa [← k.ker.sections_eq_ideal ⟨⊤, t⟩] at hm
  have hx'L1 : x'val ∈ L ^ 1 := by rwa [pow_one]
  set x' : ↥(L ^ 1) := ⟨x'val, hx'L1⟩ with hx'def
  have hx' : (x' : Γ(R, ⊤)) ∈ k.ker.sections ⊤ := hx'sect
  set σ' : Γ(k.ker.sheaf, ⊤) := k.ker.sectionMk (x' : Γ(R, ⊤)) hx' with hσ'def
  have hR := hg x' hx'
  have hισ' : (k.ker.sheafι.val.app (Opposite.op (⊤ : R.Opens))).hom σ' = x'val :=
    k.ker.sheafι_app_sectionMk _ _
  have hισ : (i.ker.sheafι.val.app (Opposite.op (⊤ : P.Opens))).hom σ = xval := by
    rw [← hσmk]
    exact i.ker.sheafι_app_sectionMk _ _
  have hg_eq : (k.ker.sheafι.val.app (Opposite.op (⊤ : R.Opens))).hom σ' =
      (l.appLE (⊤ : P.Opens) (⊤ : R.Opens) l.preimage_top.ge).hom
        ((i.ker.sheafι.val.app (Opposite.op (⊤ : P.Opens))).hom σ) := by
    rw [hισ', hισ, Stacks.Tag0CKW.appLE_top_eq_appTop, hx'valdef]
  have hsq := HodgeAtoms.conormalSquareMap_app_pullbackSectionsLE (i := i) (i' := k)
    (h := p) (q := l) e (⊤ : P.Opens) (⊤ : R.Opens) l.preimage_top.ge σ σ' hg_eq
    (⊤ : W.Opens) (by simp) (by simp)
  erw [Scheme.Hom.pullbackSectionsLE_top] at hsq
  erw [Scheme.Hom.pullbackSectionsLE_top] at hsq
  have hcon : Scheme.Modules.Hom.app (conormalSquareMap e) ⊤
        (p.pullbackSections i.conormal.obj ⊤ w) =
      Scheme.Modules.Hom.app k.conormalObjIsoPullbackKer.inv ⊤
        (k.pullbackSections k.ker.sheaf ⊤ σ') := by
    refine Eq.trans ?_ hsq
    exact (congrArg (Scheme.Modules.Hom.app (conormalSquareMap e) ⊤)
      (congrArg (p.pullbackSections i.conormal.obj ⊤) hwσ)).symm
  have step1 : f (Ideal.AssociatedGraded.mk I 1 x) =
      g (Ideal.AssociatedGraded.map l.appTop.hom hl (Ideal.AssociatedGraded.mk I 1 x)) := by
    simp only [← hfg, RingHom.comp_apply]
  have step2 : g (Ideal.AssociatedGraded.map l.appTop.hom hl
        (Ideal.AssociatedGraded.mk I 1 x)) =
      g (Ideal.AssociatedGraded.mk L 1 x') := by
    congr 1
    exact Ideal.AssociatedGraded.map_mk l.appTop.hom hl x
  exact hL.trans (step1.trans (step2.trans (hR.symm.trans
    (congrArg (normalConeSectionValue k T d) hcon.symm))))

end HodgeAtoms
