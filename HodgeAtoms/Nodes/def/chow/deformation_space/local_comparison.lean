module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
import HodgeAtoms.Nodes.«def».chow.deformation_space.regular_germs
import HodgeAtoms.Nodes.«def».chow.deformation_space.rigidity
import HodgeAtoms.Nodes.«def».chow.deformation_space.flat_base_change

public section
universe u
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Opposite Ideal.extendedReesAlgebra
open scoped TensorProduct

/-- For a morphism `s` to the affine line over `T` that is flat over `T`, the base change of the
deformation space of `I` along `s` is the base change of the deformation space of the inverse image
of `I` along the graph of the coordinate of `s`. -/
theorem Scheme.IdealSheafData.exists_deformationSpace_isPullback_graph {T V : Scheme.{u}}
    (I : T.IdealSheafData) (s : V ⟶ 𝔸(PUnit.{u + 1}; T)) [Flat (s ≫ (𝔸(PUnit.{u + 1}; T) ↘ T))]
    (J : V.IdealSheafData) (hJ : J = I.comap (s ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)))
    (γ : V ⟶ 𝔸(PUnit.{u + 1}; V)) (hγ : γ ≫ (𝔸(PUnit.{u + 1}; V) ↘ V) = 𝟙 V)
    (hγs : ∀ i, γ.appTop (AffineSpace.coord V i) = s.appTop (AffineSpace.coord T i)) :
    ∃ m : pullback (Scheme.IdealSheafData.deformationSpace J).hom γ ⟶
        (Scheme.IdealSheafData.deformationSpace I).left,
      IsPullback m (pullback.snd _ _) (Scheme.IdealSheafData.deformationSpace I).hom s := by
  subst hJ
  obtain ⟨m, hm⟩ := Scheme.IdealSheafData.exists_deformationSpace_comap_isPullback
    (s ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)) I
  have h := (IsPullback.of_hasPullback
    (Scheme.IdealSheafData.deformationSpace (I.comap (s ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)))).hom
      γ).paste_horiz hm
  have hs : γ ≫ AffineSpace.map PUnit.{u + 1} (s ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)) = s := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.map_over, ← Category.assoc, hγ, Category.id_comp]
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord, hγs]
  rw [hs] at h
  exact ⟨_, h⟩

/-- If two morphisms from `V` to the affine lines over `T` and `T'`, flat over `T` and `T'`, have
the same coordinate and pull `I` and `I'` back to the same ideal, then the base changes of the two
deformation spaces are isomorphic over `V`. -/
theorem Scheme.IdealSheafData.exists_deformationSpace_pullback_iso {T T' V : Scheme.{u}}
    (I : T.IdealSheafData) (I' : T'.IdealSheafData)
    (s : V ⟶ 𝔸(PUnit.{u + 1}; T)) (t : V ⟶ 𝔸(PUnit.{u + 1}; T'))
    [Flat (s ≫ (𝔸(PUnit.{u + 1}; T) ↘ T))] [Flat (t ≫ (𝔸(PUnit.{u + 1}; T') ↘ T'))]
    (hI : I.comap (s ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)) = I'.comap (t ≫ (𝔸(PUnit.{u + 1}; T') ↘ T')))
    (hp : ∀ i, s.appTop (AffineSpace.coord T i) = t.appTop (AffineSpace.coord T' i)) :
    ∃ e : pullback (Scheme.IdealSheafData.deformationSpace I).hom s ≅
        pullback (Scheme.IdealSheafData.deformationSpace I').hom t,
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  let γ : V ⟶ 𝔸(PUnit.{u + 1}; V) :=
    AffineSpace.homOfVector (𝟙 V) (fun i => s.appTop (AffineSpace.coord T i))
  have hγ : γ ≫ (𝔸(PUnit.{u + 1}; V) ↘ V) = 𝟙 V := AffineSpace.homOfVector_over _ _
  have hγs : ∀ i, γ.appTop (AffineSpace.coord V i) = s.appTop (AffineSpace.coord T i) :=
    fun i => AffineSpace.homOfVector_appTop_coord _ _ i
  obtain ⟨m, hm⟩ := Scheme.IdealSheafData.exists_deformationSpace_isPullback_graph I s _ rfl γ hγ hγs
  obtain ⟨m', hm'⟩ := Scheme.IdealSheafData.exists_deformationSpace_isPullback_graph I' t _ hI γ hγ
    (fun i => (hγs i).trans (hp i))
  refine ⟨hm.isoPullback.symm ≪≫ hm'.isoPullback, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hm'.isoPullback_hom_snd,
    hm.isoPullback_inv_snd]

/-- The parameter of the deformation space has regular germs. -/
theorem Scheme.IdealSheafData.isSMulRegular_deformationSpace_parameter {X : Scheme.{u}}
    (I : X.IdealSheafData) (x : (Scheme.IdealSheafData.deformationSpace I).left) :
    IsSMulRegular ((Scheme.IdealSheafData.deformationSpace I).left.presheaf.stalk x)
      ((Scheme.IdealSheafData.deformationSpace I).left.presheaf.germ ⊤ x trivial
        ((Scheme.IdealSheafData.deformationSpace I).hom.appTop
          (AffineSpace.coord X PUnit.unit))) := by
  let D := Scheme.IdealSheafData.deformationSpace I
  let b : D.left ⟶ X := D.hom ≫ (𝔸(PUnit.{u + 1}; X) ↘ X)
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := b x) (U := ⊤) trivial
  obtain ⟨c, hc, hct⟩ := Scheme.IdealSheafData.exists_deformationSpace_chart I ⟨U, hU⟩
  have hoi : IsOpenImmersion c :=
    MorphismProperty.of_isPullback hc.flip (IsAffineOpen.isOpenImmersion_fromSpec hU)
  obtain ⟨z, hz⟩ : ∃ z, (IsAffineOpen.fromSpec hU) z = b x := by
    have : b x ∈ Set.range (IsAffineOpen.fromSpec hU) := by
      rw [IsAffineOpen.range_fromSpec hU]
      exact hxU
    exact this
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := b)
    (g := IsAffineOpen.fromSpec hU) x z hz.symm
  have hx : ∃ y, c y = x := by
    refine ⟨hc.isoPullback.inv w, ?_⟩
    rw [← Scheme.Hom.comp_apply, hc.isoPullback_inv_fst]
    exact hw
  obtain ⟨y, rfl⟩ := hx
  have h1 := isSMulRegular_germ_Spec _ (isSMulRegular_tInv (I.ideal ⟨U, hU⟩)) y
  rw [← hct PUnit.unit, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1
  have e := Scheme.Hom.germ_stalkMap_apply c ⊤ y trivial
    (D.hom.appTop (AffineSpace.coord X PUnit.unit))
  intro p q hpq
  have hinj : Function.Injective (c.stalkMap y) :=
    (ConcreteCategory.bijective_of_isIso (c.stalkMap y)).1
  apply hinj
  apply h1
  have h2 := congrArg (c.stalkMap y) hpq
  simp only [smul_eq_mul, map_mul] at h2 ⊢
  erw [e] at h2
  exact h2

/-- There is at most one morphism over `V` between base changes of deformation spaces along
morphisms to the affine lines whose coordinates agree on the first of them, if the first morphism is
flat. -/
theorem Scheme.IdealSheafData.deformationSpace_pullback_hom_ext {T T' V : Scheme.{u}}
    (I : T.IdealSheafData) (I' : T'.IdealSheafData)
    (s : V ⟶ 𝔸(PUnit.{u + 1}; T)) (t : V ⟶ 𝔸(PUnit.{u + 1}; T')) [Flat s]
    (hp : ∀ i, (pullback.snd (Scheme.IdealSheafData.deformationSpace I).hom s ≫ s).appTop
        (AffineSpace.coord T i) =
      (pullback.snd (Scheme.IdealSheafData.deformationSpace I).hom s ≫ t).appTop
        (AffineSpace.coord T' i))
    (e e' : pullback (Scheme.IdealSheafData.deformationSpace I).hom s ⟶
        pullback (Scheme.IdealSheafData.deformationSpace I').hom t)
    (h : e ≫ pullback.snd _ _ = pullback.snd _ _) (h' : e' ≫ pullback.snd _ _ = pullback.snd _ _) :
    e = e' := by
  have h1 : ∀ f : pullback (Scheme.IdealSheafData.deformationSpace I).hom s ⟶
      pullback (Scheme.IdealSheafData.deformationSpace I').hom t,
      f ≫ pullback.snd _ _ = pullback.snd _ _ →
      (f ≫ pullback.fst _ _) ≫ (Scheme.IdealSheafData.deformationSpace I').hom =
        pullback.snd (Scheme.IdealSheafData.deformationSpace I).hom s ≫ t := by
    intro f hf
    rw [Category.assoc, pullback.condition, ← Category.assoc, hf]
  apply pullback.hom_ext
  · apply Scheme.IdealSheafData.deformationSpace_hom_ext I'
    · rw [h1 e h, h1 e' h']
    · intro x
      rw [h1 e h, ← hp, ← pullback.condition, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact isSMulRegular_germ_of_flat _ _
        (Scheme.IdealSheafData.isSMulRegular_deformationSpace_parameter I) x
  · rw [h, h']

end HodgeAtoms
