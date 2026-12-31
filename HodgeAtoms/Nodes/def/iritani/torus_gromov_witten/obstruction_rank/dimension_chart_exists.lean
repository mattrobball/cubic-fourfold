module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_data
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_chart_site
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Topology.JacobsonSpace
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

/-- Every map of algebraic spaces that is smooth on schemes has, at every geometric point of its
source, an etale chart on which it is smooth of some relative dimension. -/
theorem exists_spaceHomDimensionChart {Y Z : AlgSpace.{u}} (f : Y ⟶ Z) (hf : smoothSpaceHom f)
    {K : Type u} [Field K] [IsAlgClosed K]
    (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ Y) :
    ∃ r : ℕ, Nonempty (SpaceHomDimensionChart f ξ r) := by
  classical
  -- An étale atlas of the target.
  obtain ⟨Q, q, hqAtlas⟩ := Z.property.exists_etaleAtlas
  let qSpace : AlgSpace.ofScheme.obj Q ⟶ Z := ObjectProperty.homMk q
  -- Smooth representability of `f` over the atlas `q` gives a representation of the pullback.
  have hf' : IsRepresentableWith (HoldsViaSome @Smooth)
      (HodgeAtoms.Stack.ofPresheafHom f.hom) := hf
  obtain ⟨RZ, hRZSm⟩ :=
    (isRepresentableWith_iff (P := HoldsViaSome @Smooth)
      (f := HodgeAtoms.Stack.ofPresheafHom f.hom)).mp hf' |>.2.2 Q
      (HodgeAtoms.Stack.ofPresheafHom qSpace.hom)
  -- The representing algebraic space makes the underlying presheaves form a pullback square.
  obtain ⟨k, hkPB₀⟩ :=
    HodgeAtoms.Stack.SpaceRep.exists_isPullback (X := Y) (Y := Z)
      (m := HodgeAtoms.Stack.ofPresheafHom f.hom)
      (t := HodgeAtoms.Stack.ofPresheafHom qSpace.hom) RZ
  have hhom_f : HodgeAtoms.Stack.homOfStrongTrans
      (HodgeAtoms.Stack.ofPresheafHom f.hom) = f.hom := rfl
  have hhom_q : HodgeAtoms.Stack.homOfStrongTrans
      (HodgeAtoms.Stack.ofPresheafHom qSpace.hom) = qSpace.hom := rfl
  have hkPB : IsPullback k RZ.toBase f.hom qSpace.hom := hkPB₀
  -- An étale presentation of the representing space turns `RZ.toBase` into a smooth scheme map.
  obtain ⟨πZ, hπZSm⟩ := (holdsViaSome_iff_exists RZ.toBase).mp hRZSm
  let P : Scheme.{u} := πZ.U
  let fPQ : P ⟶ Q := yoneda.preimage (πZ.a ≫ RZ.toBase)
  have hSmooth_fPQ : Smooth fPQ := hπZSm
  have hmap_fPQ : yoneda.map fPQ = πZ.a ≫ RZ.toBase := Functor.map_preimage yoneda _
  -- The projection to `Y` on this presentation is again an étale atlas.
  let p_hom : yoneda.obj P ⟶ Y.obj := πZ.a ≫ k
  have hcomm_p : p_hom ≫ f.hom = yoneda.map fPQ ≫ qSpace.hom := by
    have hw := hkPB.w
    calc
      p_hom ≫ f.hom = (πZ.a ≫ k) ≫ f.hom := rfl
      _ = πZ.a ≫ (k ≫ f.hom) := Category.assoc _ _ _
      _ = πZ.a ≫ (RZ.toBase ≫ qSpace.hom) := by rw [hw]
      _ = (πZ.a ≫ RZ.toBase) ≫ qSpace.hom := (Category.assoc _ _ _).symm
      _ = yoneda.map fPQ ≫ qSpace.hom := by rw [← hmap_fPQ]
  have hkEt : MorphismProperty.presheaf @Etale k :=
    (MorphismProperty.relative_isStableUnderBaseChange @Etale).of_isPullback
      hkPB.flip hqAtlas.etale
  have hkSurj : MorphismProperty.presheaf @Surjective k :=
    (MorphismProperty.relative_isStableUnderBaseChange @Surjective).of_isPullback
      hkPB.flip hqAtlas.surjective
  have hEtComp : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    ⟨fun _ _ hf hg => by have := hf; have := hg; infer_instance⟩
  have hSurjComp : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    ⟨fun _ _ hf hg => by have := hf; have := hg; infer_instance⟩
  have hEtp : MorphismProperty.presheaf @Etale p_hom :=
    (MorphismProperty.relative_isStableUnderComposition (P := @Etale.{u}) (F := yoneda)).comp_mem
      πZ.a k πZ.isEtaleAtlas.etale hkEt
  have hSurjp : MorphismProperty.presheaf @Surjective p_hom :=
    (MorphismProperty.relative_isStableUnderComposition
        (P := @Surjective.{u}) (F := yoneda)).comp_mem
      πZ.a k πZ.isEtaleAtlas.surjective hkSurj
  have hpAtlas : EtaleAtlas p_hom := ⟨hEtp, hSurjp⟩
  let p : AlgSpace.ofScheme.obj P ⟶ Y := ObjectProperty.homMk p_hom
  -- Lift the geometric point to `P` along the étale atlas.
  let T : Scheme.{u} := Spec (CommRingCat.of K)
  let ξ' : yoneda.obj T ⟶ Y.obj := ξ.hom
  let hr := hpAtlas.relativelyRepresentable
  let u : hr.pullback ξ' ⟶ T := hr.snd ξ'
  have huEt : Etale u := hpAtlas.etale_snd ξ'
  have huSurj : Surjective u := hpAtlas.surjective_snd ξ'
  have hsubT : Subsingleton T := by
    refine ⟨fun x y => PrimeSpectrum.ext ?_⟩
    have hx : (x : PrimeSpectrum K).asIdeal = ⊥ := by
      have : (x : PrimeSpectrum K).asIdeal.IsPrime := x.isPrime
      exact Ideal.eq_bot_of_prime (x : PrimeSpectrum K).asIdeal
    have hy : (y : PrimeSpectrum K).asIdeal = ⊥ := by
      have : (y : PrimeSpectrum K).asIdeal.IsPrime := y.isPrime
      exact Ideal.eq_bot_of_prime (y : PrimeSpectrum K).asIdeal
    exact hx.trans hy.symm
  have huLFT : LocallyOfFiniteType u := inferInstance
  have hJac : JacobsonSpace (hr.pullback ξ') := LocallyOfFiniteType.jacobsonSpace u
  obtain ⟨v₀, -⟩ := (inferInstance : Surjective u).surj (IsLocalRing.closedPoint K)
  obtain ⟨v, -, hv⟩ := nonempty_inter_closedPoints (X := hr.pullback ξ') (Z := Set.univ)
    ⟨v₀, trivial⟩ isClosed_univ.isLocallyClosed
  let sec : T ⟶ hr.pullback ξ' := pointOfClosedPoint u v hv
  have hsec : sec ≫ u = 𝟙 T := pointOfClosedPoint_comp u v hv
  let fstHom : hr.pullback ξ' ⟶ P := yoneda.preimage (hr.fst ξ')
  have hfst : yoneda.map fstHom = hr.fst ξ' := Functor.map_preimage yoneda _
  let liftP : T ⟶ P := sec ≫ fstHom
  have hlift_underlying : yoneda.map liftP ≫ p_hom = ξ' := by
    have hw := hr.w ξ'
    calc
      yoneda.map liftP ≫ p_hom
          = yoneda.map (sec ≫ fstHom) ≫ p_hom := rfl
      _ = (yoneda.map sec ≫ yoneda.map fstHom) ≫ p_hom := by rw [Functor.map_comp]
      _ = yoneda.map sec ≫ (yoneda.map fstHom ≫ p_hom) := Category.assoc _ _ _
      _ = yoneda.map sec ≫ (hr.fst ξ' ≫ p_hom) := by rw [hfst]
      _ = yoneda.map sec ≫ (yoneda.map (hr.snd ξ') ≫ ξ') := by rw [hw]
      _ = yoneda.map sec ≫ (yoneda.map u ≫ ξ') := rfl
      _ = (yoneda.map sec ≫ yoneda.map u) ≫ ξ' := by simp only [Category.assoc]
      _ = yoneda.map (sec ≫ u) ≫ ξ' := by rw [Functor.map_comp]
      _ = ξ' := by
            rw [hsec]
            change (𝟙 (yoneda.obj T) : yoneda.obj T ⟶ yoneda.obj T) ≫ ξ' = ξ'
            exact Category.id_comp ξ'
  have hliftP : AlgSpace.ofScheme.map liftP ≫ p = ξ := by
    apply InducedCategory.hom_ext
    change yoneda.map liftP ≫ p_hom = ξ'
    exact hlift_underlying
  -- Shrink the source to an open neighbourhood on which the smooth scheme map has a rank.
  let base : T := IsLocalRing.closedPoint K
  obtain ⟨V, r, hxV, hVsm⟩ := fPQ.exists_smoothOfRelativeDimension_ι_comp_of_smooth (liftP base)
  have hrange : Set.range (liftP : T ⟶ P) ⊆ Set.range (V.ι : V.toScheme ⟶ P) := by
    rintro _ ⟨y, rfl⟩
    have hy : y = base := Subsingleton.elim _ _
    rw [hy]
    exact ⟨⟨liftP base, hxV⟩, rfl⟩
  let liftV : T ⟶ V.toScheme := IsOpenImmersion.lift V.ι liftP hrange
  have hliftV_fac : liftV ≫ V.ι = liftP := IsOpenImmersion.lift_fac V.ι liftP hrange
  have hsource_etale : IsEtaleSpaceHom (AlgSpace.ofScheme.map V.ι ≫ p) :=
    isEtaleSpaceHom_comp (AlgSpace.ofScheme.map V.ι) p
      (isEtaleSpaceHom_ofSchemeMap V.ι)
      (isEtaleSpaceHom_of_etaleAtlas p hpAtlas)
  have hp_comm : p ≫ f = AlgSpace.ofScheme.map fPQ ≫ qSpace := by
    apply InducedCategory.hom_ext
    change p_hom ≫ f.hom = yoneda.map fPQ ≫ qSpace.hom
    exact hcomm_p
  have hchart_comm :
      (AlgSpace.ofScheme.map V.ι ≫ p) ≫ f =
        AlgSpace.ofScheme.map (V.ι ≫ fPQ) ≫ qSpace := by
    calc
      (AlgSpace.ofScheme.map V.ι ≫ p) ≫ f
          = AlgSpace.ofScheme.map V.ι ≫ (p ≫ f) := Category.assoc _ _ _
      _ = AlgSpace.ofScheme.map V.ι ≫ (AlgSpace.ofScheme.map fPQ ≫ qSpace) := by rw [hp_comm]
      _ = (AlgSpace.ofScheme.map V.ι ≫ AlgSpace.ofScheme.map fPQ) ≫ qSpace :=
            (Category.assoc _ _ _).symm
      _ = AlgSpace.ofScheme.map (V.ι ≫ fPQ) ≫ qSpace := by rw [← Functor.map_comp]
  have hlift_final :
      AlgSpace.ofScheme.map liftV ≫ (AlgSpace.ofScheme.map V.ι ≫ p) = ξ := by
    calc
      AlgSpace.ofScheme.map liftV ≫ (AlgSpace.ofScheme.map V.ι ≫ p)
          = (AlgSpace.ofScheme.map liftV ≫ AlgSpace.ofScheme.map V.ι) ≫ p :=
              (Category.assoc _ _ _).symm
      _ = AlgSpace.ofScheme.map (liftV ≫ V.ι) ≫ p := by rw [← Functor.map_comp]
      _ = AlgSpace.ofScheme.map liftP ≫ p := by rw [hliftV_fac]
      _ = ξ := hliftP
  refine ⟨r, ⟨{
    source := V.toScheme
    target := Q
    sourceMap := AlgSpace.ofScheme.map V.ι ≫ p
    targetMap := qSpace
    source_etale := hsource_etale
    target_etale := isEtaleSpaceHom_of_etaleAtlas qSpace hqAtlas
    chart := V.ι ≫ fPQ
    smooth := hVsm
    comm := hchart_comm
    lift := liftV
    lift_comp := hlift_final }⟩⟩

end HodgeAtoms.Stack
