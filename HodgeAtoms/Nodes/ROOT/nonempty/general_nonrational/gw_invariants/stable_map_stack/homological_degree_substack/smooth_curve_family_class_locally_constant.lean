module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_of_parametrization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.maps_to_line_for_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.fiber_sphere_class_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.etale_point_map_local_homeo
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import Mathlib.Topology.IsLocalHomeomorph
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- Postcomposing every map in a stable-map homology class by a fixed continuous map
pushes the class forward. -/
private theorem stableMapHomologyClass_comp_continuousMap
    (C Y : Over B) (q : C ⟶ Y) (V : Type) [Fintype V]
    (u : V → ContinuousMap (ComplexPoint P) (ComplexPoint C)) :
    stableMapHomologyClass Y V (fun v => (Point.continuousMap q).comp (u v)) =
      (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
        (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (Point.continuousMap q))).hom
        (stableMapHomologyClass C V u) := by
  obtain ⟨c₁, hc₁, h₁⟩ := stableMapHomologyClass_exists_fundamental C V u
  obtain ⟨c₂, hc₂, h₂⟩ := stableMapHomologyClass_exists_fundamental Y V
    (fun v => (Point.continuousMap q).comp (u v))
  haveI : SmoothOfRelativeDimension 1 (P).hom :=
    projective_space_smooth_relative_dimension 1
  haveI : IsProjective (P).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  haveI : ConnectedSpace (P).left := projective_line_connected
  have hcc : c₂ = c₁ :=
    (integral_complex_fundamental_class 1 P).unique hc₂ hc₁
  rw [h₂, h₁, hcc, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp [TopCat.ofHom_comp, Functor.map_comp]

/-- At a complex point with a chosen parametrization, the fiber class factors through
the total marked curve: the map `f` to `Y` of that curve, applied to the homology
class of the normalized sphere maps into the total curve. -/
private theorem complexFiberClass_eq_pushforward_totalCurve
    (Y S : Over B) (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n)
    (s : ComplexPoint S) (p : ComplexFiberParametrization Y n ξ s) :
    ∃ (f : Over.mk (ξ.of.obj.curve.toBase ≫ S.hom) ⟶ Y)
      (ν : ∀ v : complexFiberComponents Y n ξ s,
        P ⟶ Over.mk (ξ.of.obj.curve.toBase ≫ S.hom)),
      f.left = ξ.of.obj.map ≫ pullback.fst Y.hom S.hom ∧
      (∀ v, (ν v).left = (p.iso v).hom ≫
        ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
          (p.component v)).ι ≫
        (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization ≫
        pullback.fst ξ.of.obj.curve.toBase s.left) ∧
      (∀ v, ν v ≫ f = complexFiberFamilyOf Y n ξ s p v) ∧
      complexFiberClass Y S n ξ s =
        (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
          (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (Point.continuousMap f))).hom
          (stableMapHomologyClass (Over.mk (ξ.of.obj.curve.toBase ≫ S.hom))
            (complexFiberComponents Y n ξ s) (fun v => Point.continuousMap (ν v))) := by
  have hfproof : (ξ.of.obj.map ≫ pullback.fst Y.hom S.hom) ≫ Y.hom =
      ξ.of.obj.curve.toBase ≫ S.hom := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ξ.of.obj.w]
  have hνproof : ∀ v, ((p.iso v).hom ≫
        ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
          (p.component v)).ι ≫
        (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization ≫
        pullback.fst ξ.of.obj.curve.toBase s.left) ≫
      (ξ.of.obj.curve.toBase ≫ S.hom) = ProjectiveSpace.toBase (Fin 2) B := by
    intro v
    have hs : s.left ≫ S.hom = 𝟙 B := s.w
    simp only [Category.assoc, pullback.condition_assoc, hs, Category.comp_id]
    exact p.iso_over v
  have hmap : ((Stack.markedMapPull Y.hom n s).obj ξ).of.obj.map =
      (ξ.of.obj.pullback s.left).map ≫
        pullback.map (pullback.snd Y.hom S.hom) s.left Y.hom (Over.mk (𝟙 B)).hom
          (pullback.fst Y.hom S.hom) (𝟙 B) S.hom
          (by simp [pullback.condition]) (by simp) := rfl
  have hkey : ((Stack.markedMapPull Y.hom n s).obj ξ).of.obj.map ≫
        pullback.fst Y.hom (𝟙 B) =
      pullback.fst ξ.of.obj.curve.toBase s.left ≫ ξ.of.obj.map ≫
        pullback.fst Y.hom S.hom := by
    apply Eq.trans (congrArg (· ≫ pullback.fst Y.hom (𝟙 B)) hmap)
    apply Eq.trans (Category.assoc _ _ _)
    apply Eq.trans (congrArg ((ξ.of.obj.pullback s.left).map ≫ ·)
      (Stacks.CategoryTheory.Limits.pullback.map_fst _ _ _ _ _ _ _ _ _))
    apply Eq.trans (Category.assoc _ _ _).symm
    apply Eq.trans (congrArg (· ≫ pullback.fst Y.hom S.hom)
      (ξ.of.obj.pullback_map_fst s.left))
    exact Category.assoc _ _ _
  have hcompv : ∀ v, (Over.homMk ((p.iso v).hom ≫
        ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
          (p.component v)).ι ≫
        (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization ≫
        pullback.fst ξ.of.obj.curve.toBase s.left) (hνproof v) :
        P ⟶ Over.mk (ξ.of.obj.curve.toBase ≫ S.hom)) ≫
      (Over.homMk (ξ.of.obj.map ≫ pullback.fst Y.hom S.hom) hfproof :
        Over.mk (ξ.of.obj.curve.toBase ≫ S.hom) ⟶ Y) =
      complexFiberFamilyOf Y n ξ s p v := by
    intro v
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, Over.homMk_left, complexFiberFamilyOf_left, Category.assoc]
    exact congrArg (fun m => ((p.iso v).hom ≫
      ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
        (p.component v)).ι ≫
      (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization) ≫ m)
      hkey.symm
  refine ⟨Over.homMk (ξ.of.obj.map ≫ pullback.fst Y.hom S.hom) hfproof,
    fun v => Over.homMk ((p.iso v).hom ≫
      ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
        (p.component v)).ι ≫
      (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization ≫
      pullback.fst ξ.of.obj.curve.toBase s.left) (hνproof v), rfl, fun v => rfl,
    fun v => hcompv v, ?_⟩
  rw [complexFiberClass_eq_of_parametrization Y S n ξ s p]
  have hcont : ∀ v, Point.continuousMap (complexFiberFamilyOf Y n ξ s p v) =
      (Point.continuousMap (Over.homMk (ξ.of.obj.map ≫ pullback.fst Y.hom S.hom) hfproof :
        Over.mk (ξ.of.obj.curve.toBase ≫ S.hom) ⟶ Y)).comp
        (Point.continuousMap (Over.homMk ((p.iso v).hom ≫
          ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
            (p.component v)).ι ≫
          (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization ≫
          pullback.fst ξ.of.obj.curve.toBase s.left) (hνproof v) :
          P ⟶ Over.mk (ξ.of.obj.curve.toBase ≫ S.hom))) := by
    intro v
    rw [← hcompv v]
    ext z
    rfl
  rw [funext hcont]
  exact stableMapHomologyClass_comp_continuousMap _ _ _ _ _

/-- Local constancy near a point follows from local constancy over every affine base: shrink to an
affine open neighbourhood of the point, lift the point to that open, and push the open
neighbourhood forward along the open inclusion. -/
private theorem smoothCurveFamily_class_locally_constant_of_affine
    (haffine : ∀ (Y' S' : Over B) [AlgebraicGeometry.IsIntegral S'.left] [QuasiCompact S'.hom]
      [SmoothOfRelativeDimension 1 S'.hom] [IsAffine S'.left],
      ∀ (n : ℕ) (ξ' : Stack.MarkedMapObject Y'.hom S'.hom n) (b : ComplexPoint S'),
        ∃ U : Set (ComplexPoint S'), IsOpen U ∧ b ∈ U ∧
          ∀ c ∈ U, complexFiberClass Y' S' n ξ' c = complexFiberClass Y' S' n ξ' b)
    (Y S : Over B)
    [AlgebraicGeometry.IsIntegral S.left] [QuasiCompact S.hom] [SmoothOfRelativeDimension 1 S.hom]
    (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n)
    (b₀ : ComplexPoint S) :
    ∃ U : Set (ComplexPoint S), IsOpen U ∧ b₀ ∈ U ∧
      ∀ b ∈ U, complexFiberClass Y S n ξ b = complexFiberClass Y S n ξ b₀ := by
  obtain ⟨U, hUaff, hbU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (x := b₀.underlying)
      (U := (⊤ : S.left.Opens)) (by simp)
  haveI : Nonempty (ComplexPoint.openScheme S U).left :=
    ⟨⟨b₀.underlying, hbU⟩⟩
  haveI : IsAffine (ComplexPoint.openScheme S U).left := hUaff
  haveI : AlgebraicGeometry.IsIntegral (ComplexPoint.openScheme S U).left :=
    AlgebraicGeometry.isIntegral_of_isOpenImmersion U.ι
  haveI : SmoothOfRelativeDimension 1 (ComplexPoint.openScheme S U).hom :=
    AlgebraicGeometry.Scheme.Opens.smoothOfRelativeDimension_ι_comp U 1 S.hom
  haveI : QuasiCompact (ComplexPoint.openScheme S U).hom :=
    AlgebraicGeometry.quasiCompact_of_compactSpace _
  haveI : IsImmersion (ComplexPoint.openInclusion S U).left :=
    inferInstanceAs (IsImmersion U.ι)
  have hbmem : b₀ ∈ Set.range (Point.map (ComplexPoint.openInclusion S U)) := by
    rw [ComplexPoint.range_map_of_isImmersion]
    show b₀.underlying ∈ Set.range U.ι
    rw [Scheme.Opens.range_ι]
    exact hbU
  obtain ⟨b₀', hb₀'⟩ := hbmem
  obtain ⟨V, hVopen, hbV, hVconst⟩ := haffine Y (ComplexPoint.openScheme S U) n
    ((Stack.markedMapPull Y.hom n (ComplexPoint.openInclusion S U)).obj ξ) b₀'
  refine ⟨Point.map (ComplexPoint.openInclusion S U) '' V, ?_, ?_, ?_⟩
  · exact (ComplexPoint.isOpenEmbedding_map_open S U).isOpenMap V hVopen
  · exact ⟨b₀', hbV, hb₀'⟩
  · rintro b ⟨c, hcV, rfl⟩
    calc complexFiberClass Y S n ξ (Point.map (ComplexPoint.openInclusion S U) c)
        = complexFiberClass Y (ComplexPoint.openScheme S U) n
            ((Stack.markedMapPull Y.hom n (ComplexPoint.openInclusion S U)).obj ξ) c :=
          (complexFiberClass_pullback Y S (ComplexPoint.openScheme S U) n
            (ComplexPoint.openInclusion S U) ξ c).symm
      _ = complexFiberClass Y (ComplexPoint.openScheme S U) n
            ((Stack.markedMapPull Y.hom n (ComplexPoint.openInclusion S U)).obj ξ) b₀' :=
          hVconst c hcV
      _ = complexFiberClass Y S n ξ (Point.map (ComplexPoint.openInclusion S U) b₀') :=
          complexFiberClass_pullback Y S (ComplexPoint.openScheme S U) n
            (ComplexPoint.openInclusion S U) ξ b₀'
      _ = complexFiberClass Y S n ξ b₀ := by rw [hb₀']

/-- Local constancy near a point also follows from local constancy over every affine base
after an étale base change whose map on complex points is a local homeomorphism: shrink
the neighbourhood from the affine case to the source of a local chart of the étale map
at the lifted point and push it forward. -/
private theorem smoothCurveFamily_class_locally_constant_of_etale
    (haffine : ∀ (Y' S' : Over B) [AlgebraicGeometry.IsIntegral S'.left] [QuasiCompact S'.hom]
      [SmoothOfRelativeDimension 1 S'.hom] [IsAffine S'.left],
      ∀ (n : ℕ) (ξ' : Stack.MarkedMapObject Y'.hom S'.hom n) (b : ComplexPoint S'),
        ∃ U : Set (ComplexPoint S'), IsOpen U ∧ b ∈ U ∧
          ∀ c ∈ U, complexFiberClass Y' S' n ξ' c = complexFiberClass Y' S' n ξ' b)
    (Y S : Over B)
    [AlgebraicGeometry.IsIntegral S.left] [QuasiCompact S.hom] [SmoothOfRelativeDimension 1 S.hom]
    (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n)
    (b₀ : ComplexPoint S)
    (S' : Over B) [AlgebraicGeometry.IsIntegral S'.left] [QuasiCompact S'.hom]
    [SmoothOfRelativeDimension 1 S'.hom] [IsAffine S'.left]
    (a : S' ⟶ S) (ha : IsLocalHomeomorph (Point.map a))
    (b₀' : ComplexPoint S') (hb₀' : Point.map a b₀' = b₀) :
    ∃ U : Set (ComplexPoint S), IsOpen U ∧ b₀ ∈ U ∧
      ∀ b ∈ U, complexFiberClass Y S n ξ b = complexFiberClass Y S n ξ b₀ := by
  obtain ⟨e, hb₀e, hfe⟩ := ha b₀'
  obtain ⟨V, hVopen, hbV, hVconst⟩ := haffine Y S' n
    ((Stack.markedMapPull Y.hom n a).obj ξ) b₀'
  refine ⟨Point.map a '' (e.source ∩ V), ?_, ?_, ?_⟩
  · have himg : Point.map a '' (e.source ∩ V) = e '' (e.source ∩ V) := by
      rw [hfe]
    rw [himg]
    exact e.isOpen_image_of_subset_source
      (e.open_source.inter hVopen) Set.inter_subset_left
  · exact ⟨b₀', ⟨hb₀e, hbV⟩, hb₀'⟩
  · rintro b ⟨c, ⟨-, hcV⟩, rfl⟩
    calc complexFiberClass Y S n ξ (Point.map a c)
        = complexFiberClass Y S' n ((Stack.markedMapPull Y.hom n a).obj ξ) c :=
          (complexFiberClass_pullback Y S S' n a ξ c).symm
      _ = complexFiberClass Y S' n ((Stack.markedMapPull Y.hom n a).obj ξ) b₀' :=
          hVconst c hcV
      _ = complexFiberClass Y S n ξ (Point.map a b₀') :=
          complexFiberClass_pullback Y S S' n a ξ b₀'
      _ = complexFiberClass Y S n ξ b₀ := by rw [hb₀']

/-- Core assembly: given the étale base change and the maps to the projective line of
`exists_etale_maps_to_projectiveLine_degreeMatrix`, the fiber class is locally constant. The
component spheres of nearby fibers have the same total class in the marked curve; push that
class to the target, and push the neighbourhood forward along the étale map, a local
homeomorphism on complex points. -/
private theorem smoothCurveFamily_class_locally_constant_of_mapsToLine
    (Y S : Over B)
    [AlgebraicGeometry.IsIntegral S.left] [QuasiCompact S.hom]
    [SmoothOfRelativeDimension 1 S.hom] [IsAffine S.left]
    (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n)
    (b₀ : ComplexPoint S)
    (S' : Over B) [AlgebraicGeometry.IsIntegral S'.left] [QuasiCompact S'.hom]
    [SmoothOfRelativeDimension 1 S'.hom] [IsAffine S'.left]
    (a : S' ⟶ S) (ha : Etale a.left) (b₀' : ComplexPoint S') (hb₀' : Point.map a b₀' = b₀)
    (hproj : IsProjective (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase))
    (h : ∀ v : complexFiberComponents Y n ((Stack.markedMapPull Y.hom n a).obj ξ) b₀',
      Over.mk ((((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase) ≫ S'.hom) ⟶ P)
    (hdeg : ∀ (p' : ComplexFiberParametrization Y n ((Stack.markedMapPull Y.hom n a).obj ξ) b₀')
      (v : complexFiberComponents Y n ((Stack.markedMapPull Y.hom n a).obj ξ) b₀'),
      letI : (ℙ(Fin 2; B)).Over B := ⟨ProjectiveSpace.toBase (Fin 2) B⟩
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          ((((p'.iso v).hom : (P).left ⟶ _) ≫
            ((pullback (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase)
                b₀'.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
              (p'.component v)).ι ≫
            (pullback (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase)
                b₀'.left).fromGenericPointScheme.fromNormalization ≫
            pullback.fst (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase)
              b₀'.left) ≫ (h v).left)).obj projectiveLineO1) = 1) ∧
      ∀ w : complexFiberComponents Y n ((Stack.markedMapPull Y.hom n a).obj ξ) b₀', w ≠ v →
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          ((((p'.iso w).hom : (P).left ⟶ _) ≫
            ((pullback (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase)
                b₀'.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
              (p'.component w)).ι ≫
            (pullback (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase)
                b₀'.left).fromGenericPointScheme.fromNormalization ≫
            pullback.fst (((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase)
              b₀'.left) ≫ (h v).left)).obj projectiveLineO1) = 0) :
    ∃ U : Set (ComplexPoint S), IsOpen U ∧ b₀ ∈ U ∧
      ∀ b ∈ U, complexFiberClass Y S n ξ b = complexFiberClass Y S n ξ b₀ := by
  have : AlgebraicGeometry.IsProjective
      ((Stack.markedMapPull Y.hom n a).obj ξ).of.obj.curve.toBase := hproj
  obtain ⟨V', hV'open, hbV', hV'sum⟩ := exists_open_stableMapHomologyClass_eq_of_degreeMatrix
    Y n ((Stack.markedMapPull Y.hom n a).obj ξ) b₀' h hdeg
  have hV'const : ∀ c ∈ V', complexFiberClass Y S' n ((Stack.markedMapPull Y.hom n a).obj ξ) c =
      complexFiberClass Y S' n ((Stack.markedMapPull Y.hom n a).obj ξ) b₀' := by
    intro c hc
    obtain ⟨p⟩ := complexFiberParametrization_nonempty Y n
      ((Stack.markedMapPull Y.hom n a).obj ξ) c
    obtain ⟨p₀⟩ := complexFiberParametrization_nonempty Y n
      ((Stack.markedMapPull Y.hom n a).obj ξ) b₀'
    obtain ⟨f, ν, hf, hν, -, hcl⟩ := complexFiberClass_eq_pushforward_totalCurve Y S' n
      ((Stack.markedMapPull Y.hom n a).obj ξ) c p
    obtain ⟨f₀, ν₀, hf₀, hν₀, -, hcl₀⟩ := complexFiberClass_eq_pushforward_totalCurve Y S' n
      ((Stack.markedMapPull Y.hom n a).obj ξ) b₀' p₀
    have hff : f = f₀ := Over.OverMorphism.ext (hf.trans hf₀.symm)
    rw [hcl, hcl₀, hff, hV'sum c hc p p₀ ν ν₀ hν hν₀]
  have haLH : IsLocalHomeomorph (Point.map a) :=
    isLocalHomeomorph_pointMap_of_etale a ha inferInstance inferInstance
  obtain ⟨e, hb₀e, hfe⟩ := haLH b₀'
  refine ⟨Point.map a '' (e.source ∩ V'), ?_, ?_, ?_⟩
  · have himg : Point.map a '' (e.source ∩ V') = e '' (e.source ∩ V') := by
      rw [hfe]
    rw [himg]
    exact e.isOpen_image_of_subset_source (e.open_source.inter hV'open) Set.inter_subset_left
  · exact ⟨b₀', ⟨hb₀e, hbV'⟩, hb₀'⟩
  · rintro b ⟨c, ⟨-, hcV⟩, rfl⟩
    calc complexFiberClass Y S n ξ (Point.map a c)
        = complexFiberClass Y S' n ((Stack.markedMapPull Y.hom n a).obj ξ) c :=
          (complexFiberClass_pullback Y S S' n a ξ c).symm
      _ = complexFiberClass Y S' n ((Stack.markedMapPull Y.hom n a).obj ξ) b₀' :=
          hV'const c hcV
      _ = complexFiberClass Y S n ξ (Point.map a b₀') :=
          complexFiberClass_pullback Y S S' n a ξ b₀'
      _ = complexFiberClass Y S n ξ b₀ := by rw [hb₀']

/-- The affine case: apply the maps-to-line lemma after an étale base change and assemble. -/
private theorem smoothCurveFamily_class_locally_constant_of_affine_base
    (Y S : Over B)
    [AlgebraicGeometry.IsIntegral S.left] [QuasiCompact S.hom]
    [SmoothOfRelativeDimension 1 S.hom] [IsAffine S.left]
    (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n)
    (b₀ : ComplexPoint S) :
    ∃ U : Set (ComplexPoint S), IsOpen U ∧ b₀ ∈ U ∧
      ∀ b ∈ U, complexFiberClass Y S n ξ b = complexFiberClass Y S n ξ b₀ := by
  obtain ⟨S', hi₁, hi₂, hi₃, hi₄, a, ha, b₀', hb₀', hproj, h, hdeg⟩ :=
    exists_etale_maps_to_projectiveLine_degreeMatrix Y S n ξ b₀
  haveI := hi₁
  haveI := hi₂
  haveI := hi₃
  haveI := hi₄
  exact smoothCurveFamily_class_locally_constant_of_mapsToLine Y S n ξ b₀ S' a ha b₀' hb₀'
    hproj h hdeg

/-- The integral homology class of a marked-map fiber is locally constant near each point of a smooth complex curve. -/
@[blueprint "smooth_curve_family_class_locally_constant"]
theorem smoothCurveFamily_class_locally_constant
    (Y S : Over B)
    [AlgebraicGeometry.IsIntegral S.left] [QuasiCompact S.hom] [SmoothOfRelativeDimension 1 S.hom]
    (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n)
    (b₀ : ComplexPoint S) :
    ∃ U : Set (ComplexPoint S), IsOpen U ∧ b₀ ∈ U ∧
      ∀ b ∈ U, complexFiberClass Y S n ξ b = complexFiberClass Y S n ξ b₀ := by
  exact smoothCurveFamily_class_locally_constant_of_affine
    (fun Y' S' _ _ _ _ n ξ' b => smoothCurveFamily_class_locally_constant_of_affine_base Y' S' n ξ' b)
    Y S n ξ b₀
end HodgeAtoms
