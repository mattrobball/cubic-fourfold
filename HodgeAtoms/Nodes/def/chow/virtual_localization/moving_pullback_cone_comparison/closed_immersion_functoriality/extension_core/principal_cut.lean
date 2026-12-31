module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.change_ambient
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_principalCut {X B : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X B} (c : RelativeConeEmbeddingChart p)
    [AlgebraicGeometry.IsClosedImmersion c.i] [IsAffine c.P] [AlgebraicGeometry.IsIntegral c.P]
    (x : c.U) (F : c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩) (hne : F.val ≠ 0) :
    let I := Scheme.IdealSheafData.ofIdealTop (Ideal.span {F.val})
    ∀ {V : Scheme} (o : V ⟶ I.subscheme) [IsOpenImmersion o],
      c.i x ∈ Set.range (o ≫ I.subschemeι) →
      IsRepresentableWith (HoldsViaSome @Smooth)
        ((schemeStackMap (o ≫ I.subschemeι)).vcomp c.toTarget) →
    ∃ (a : RelativeConeEmbeddingChart p) (y : a.U),
      StackPoints.ofScheme a.toSource y = StackPoints.ofScheme c.toSource x ∧
      ∃ j : a.P ⟶ c.P, Topology.IsInducing j ∧ ¬ DenseRange j := by
  intro I V o ho hx hsm
  have hker : I.subschemeι.ker ≤ c.i.ker := by
    rw [I.ker_subschemeι, Scheme.IdealSheafData.ofIdealTop_le_ker_iff,
      c.i.ker_appTop_eq_ideal_ker, Ideal.span_singleton_le_iff_mem]
    exact F.property
  let k := AlgebraicGeometry.IsClosedImmersion.lift I.subschemeι c.i hker
  have hk : k ≫ I.subschemeι = c.i :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hkc : AlgebraicGeometry.IsClosedImmersion k :=
    AlgebraicGeometry.IsClosedImmersion.isClosedImmersion_lift _ _ _
  obtain ⟨v,hv⟩ := hx
  have hv' : o v = k x := by
    apply I.subschemeι.isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hk]
    exact hv
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := o) (g := k) v x hv'
  have hcomm : pullback.fst o k ≫ o ≫ I.subschemeι = pullback.snd o k ≫ c.i := by
    rw [← Category.assoc, pullback.condition, Category.assoc, hk]
  have hnd : ¬ DenseRange (o ≫ I.subschemeι) := by
    intro hd
    have hdom : IsDominant (o ≫ I.subschemeι) := ⟨hd⟩
    have hinj := (isSchemeTheoreticallyDominant_iff_appTop_injective _).mp
      (IsSchemeTheoreticallyDominant.of_isDominant (o ≫ I.subschemeι))
    have hzero : F.val ∈ RingHom.ker I.subschemeι.appTop.hom := by
      rw [← Ideal.span_singleton_le_iff_mem, ← Scheme.IdealSheafData.ofIdealTop_le_ker_iff,
        I.ker_subschemeι]
    apply hne
    apply hinj
    rw [map_zero, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, RingHom.mem_ker.mp hzero,
      map_zero]
  obtain ⟨a,y,hy,h⟩ := coneSpecialization_changeAmbient c (o ≫ I.subschemeι)
    (pullback.snd o k) (pullback.fst o k) hcomm hsm z
    (fun P _ => ∃ j : P ⟶ c.P, Topology.IsInducing j ∧ ¬ DenseRange j)
    ⟨o ≫ I.subschemeι, I.subschemeι.isClosedEmbedding.isInducing.comp
      o.isOpenEmbedding.isInducing,hnd⟩
  rw [hz] at hy
  exact ⟨a,y,hy,h⟩

end HodgeAtoms.Stack
