module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_cover_square
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_moduli_triangle
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_differential
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.descent_zero_of_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.smooth_cotangent

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Pretriangulated AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme
set_option backward.isDefEq.respectTransparency false

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "dm(" T ")" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- Remove the units from the composite cell of a square over a common map. -/
theorem unit_square_cell {B : Type*} [Bicategory B] {N M C W D : B}
    (n : N ⟶ M) (p : M ⟶ D) (σ : N ⟶ C) (j : C ⟶ W) (a : W ⟶ D) (d : n ≫ p ≅ (σ ≫ j) ≫ a) :
    Bicategory.whiskerRightIso (ρ_ n ≪≫ (λ_ n).symm) p ≪≫
        ((α_ (𝟙 N) n p) ≪≫ Bicategory.whiskerLeftIso (𝟙 N) d ≪≫
          (α_ (𝟙 N) (σ ≫ j) a).symm ≪≫ Bicategory.whiskerRightIso (λ_ (σ ≫ j)) a ≪≫ α_ σ j a) =
      Bicategory.whiskerRightIso (ρ_ n) p ≪≫ d ≪≫ α_ σ j a := by
  apply Iso.ext
  simp

private theorem cancel_units {C : Type*} [Category* C] {a b c d : C} (E : a ⟶ b) (I : b ⟶ c)
    (K : c ⟶ d) (p : a ⟶ a) (hp : p = 𝟙 a) :
    p ≫ ((𝟙 a ≫ E ≫ 𝟙 b ≫ I ≫ 𝟙 c) ≫ K) ≫ 𝟙 d = (𝟙 a ≫ E) ≫ I ≫ K := by
  subst hp
  simp

private theorem pullback_of_eq_id {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (g : St[X] ⟶ St[X]) (hg : g = 𝟙 St[X]) (A : DerivedCategory (DifferentialStackModules X)) :
    Nonempty ((dmStackDerivedPullback g hX hX).obj A ≅ A) := by
  subst hg
  exact ⟨(dmDerivedPullbackIdentityIso X hX).app A⟩

/-- For a smooth map of schemes the cotangent complex is the sheaf of differentials in degree zero. -/
theorem differentials_iso_dmEtaleCotangentComplex {B S : Scheme.{0}} (b : B ⟶ S) [Smooth b] :
    Nonempty ((DerivedCategory.singleFunctor _ 0).obj (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap b) dm(S) dm(B)).structureMap).1 ≅
      dmEtaleCotangentComplex (schemeStackMap b) dm(B) dm(S)) := by
  let φ := inducedEtaleRingedToposMorphism (schemeStackMap b) dm(S) dm(B)
  have hα : IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose) :=
    (smoothEtaleCotangentComparison b dm(B) dm(S)).1
  exact ⟨(asIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose)).symm ≪≫
    eqToIso (dmEtaleCotangentComplex_eq (schemeStackMap b) dm(B) dm(S)).symm⟩

/-- For a smooth map of schemes every presentation of the relative cotangent complex gives the sheaf of
differentials in degree zero. -/
theorem cotangentObject_iso_of_smooth {B S : Scheme.{0}} (b : B ⟶ S) [Smooth b]
    (H : RelativeDmCotangentPresentation (X := schemeStack B) (S := schemeStack S) (schemeStackMap b)) :
    Nonempty (H.cotangentObject dm(B) dm(S).isAlgebraicStack ≅
      dmEtaleCotangentComplex (schemeStackMap b) dm(B) dm(S)) := by
  let g : StackInGroupoids.Hom (schemeStack B) (schemeStack B) := schemeStackMap (𝟙 B)
  let D : RelativeDmCotangentPresentation g := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g)
    dm(B) dm(B).isAlgebraicStack (schemeStackSmoothAtlas B)
  let e : 𝟙 St[schemeStack B] ≫ schemeStackMap b ≅ g ≫ schemeStackMap b :=
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (schemeStackMap b) ≪≫
      (schemeStackMapCompIso (𝟙 B) b b (Category.id_comp b)).symm
  obtain ⟨a, w, tr⟩ := verticalSmoothModuliTriangle dm(B) dm(B) dm(S) g b (schemeStackMap b) H D e
  have hz : IsZero (D.cotangentObject dm(B) dm(B).isAlgebraicStack) := isZero_identityPresentation B D
  have ha : IsIso a := (Triangle.isZero₃_iff_isIso₁ _ tr).1 hz
  have hg : g = 𝟙 St[schemeStack B] := strongTrans_eq_of_pt (P := yoneda.obj B) (fun _ _ => rfl)
  obtain ⟨i⟩ := pullback_of_eq_id dm(B) g hg ((DerivedCategory.singleFunctor _ 0).obj
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap b) dm(S) dm(B)).structureMap).1)
  obtain ⟨o⟩ := differentials_iso_dmEtaleCotangentComplex b
  exact ⟨(asIso a).symm ≪≫ i ≪≫ o⟩

/-- The cotangent complex of a smooth map of schemes is stable under every base change of schemes. -/
theorem dmEtaleCotangentComplex_baseChange_of_smooth {B S C W : Scheme.{0}} {b : B ⟶ S} {u : C ⟶ B}
    {j : C ⟶ W} {k : W ⟶ S} [Smooth b] [Smooth j] (h : IsPullback u j b k) :
    Nonempty ((dmStackDerivedPullback (schemeStackMap u) dm(B) dm(C)).obj
        (dmEtaleCotangentComplex (schemeStackMap b) dm(B) dm(S)) ≅
      dmEtaleCotangentComplex (schemeStackMap j) dm(C) dm(W)) := by
  obtain ⟨c, hc⟩ := exists_twoCartesianCell (schemePullbackIsTwoCartesian h)
  let H := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack B) (S := schemeStack S)
    (f := schemeStackMap b) dm(B) dm(S).isAlgebraicStack (schemeStackSmoothAtlas S)
  let G := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack C) (S := schemeStack W)
    (f := schemeStackMap j) dm(C) dm(W).isAlgebraicStack (schemeStackSmoothAtlas W)
  obtain ⟨s, h₁, h₂, h₃, h₄⟩ := hc.exists_square
  let sq : TwoCartesianSquareAt (schemeStackMap b) (schemeStackMap k) (schemeStackMap u)
    (schemeStackMap j) := TwoCartesianSquareAt.mk s h₁ h₂ h₃
  have hi := isIso_cotangentDescent_of_smooth b j dm(B) dm(S) dm(C) dm(W) (schemeStackMap u)
    (schemeStackMap k) sq H G
  obtain ⟨x⟩ := cotangentObject_iso_of_smooth b H
  obtain ⟨y⟩ := cotangentObject_iso_of_smooth j G
  exact ⟨(dmStackDerivedPullback (schemeStackMap u) dm(B) dm(C)).mapIso x.symm ≪≫ @asIso _ _ _ _ _ hi ≪≫ y⟩

/-- Two triangles, one of them the image of a triangle under a triangulated functor, with compatible
isomorphisms of the second and third objects have isomorphic first objects. -/
theorem fibreIso_of_mapped_triangle {C D : Type*} [Category* C] [Category* D] [HasZeroObject C]
    [HasZeroObject D] [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) (hF : ∃ _ : F.CommShift ℤ, F.IsTriangulated)
    {X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {h : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) {Y₁ Y₂ Y₃ : D} {f' : Y₁ ⟶ Y₂} {g' : Y₂ ⟶ Y₃}
    {h' : Y₃ ⟶ Y₁⟦(1 : ℤ)⟧} (hT' : Triangle.mk f' g' h' ∈ distTriang D)
    (c₂ : F.obj X₂ ⟶ Y₂) (c₃ : F.obj X₃ ⟶ Y₃) (i₂ : IsIso c₂) (i₃ : IsIso c₃)
    (comm : F.map g ≫ c₃ = c₂ ≫ g') : Nonempty (F.obj X₁ ≅ Y₁) := by
  obtain ⟨_, _⟩ := hF
  have hm := F.map_distinguished _ hT
  obtain ⟨z, h₁, h₂⟩ := complete_distinguished_triangle_morphism₁ _ _ hm hT' c₂ c₃ comm
  have : IsIso z := isIso₁_of_isIso₂₃ (Triangle.homMk _ _ z c₂ c₃ h₁ comm h₂) hm hT' i₂ i₃
  exact ⟨asIso z⟩

/-- Let `i : B' ⟶ D` be the base change of a smooth map of schemes `b : B ⟶ S`, and let `W ⟶ D` be a
smooth atlas. Its base change to `B'` is the scheme `C = B ×_S W`, with a cell for which the square is
2-Cartesian. -/
theorem exists_schemeAtlas_baseChange
    {B' D : StackInGroupoids.{0}} {B S : Scheme.{0}} (b : B ⟶ S) [Smooth b]
    (i : St[B'] ⟶ St[D]) (r : St[B'] ⟶ St[schemeStack B]) (s : St[D] ⟶ St[schemeStack S])
    (hcart : IsTwoCartesian i r s (schemeStackMap b)) (A : SmoothAtlas St[D]) :
    ∃ (C : Scheme.{0}) (u : C ⟶ B) (j : C ⟶ A.U) (k : A.U ⟶ S) (_ : Smooth j) (_ : IsPullback u j b k)
      (l : St[schemeStack C] ⟶ St[B'])
      (β : l ≫ i ≅ (show St[schemeStack C] ⟶ St[schemeStack A.U] from schemeStackMap j) ≫ A.map),
      Nonempty (l ≫ r ≅ schemeStackMap u) ∧
      IsRepresentableWith (HoldsViaSome @Smooth) l ∧ IsRepresentableWith (HoldsViaSome @Surjective) l ∧
      IsTwoCartesianWithCell (F := B') (X := D) (F' := schemeStack C) (X' := schemeStack A.U)
        i A.map l (schemeStackMap j) β := by
  let W := A.U
  let a : St[schemeStack W] ⟶ St[D] := A.map
  obtain ⟨k, ⟨ek⟩⟩ := exists_schemeStackMap_iso (a ≫ s)
  let C := pullback b k
  let u : C ⟶ B := pullback.fst b k
  let j : C ⟶ W := pullback.snd b k
  have hp : IsPullback u j b k := IsPullback.of_hasPullback b k
  have hj : Smooth j := inferInstance
  let j' : St[schemeStack C] ⟶ St[schemeStack W] := schemeStackMap j
  let u' : St[schemeStack C] ⟶ St[schemeStack B] := schemeStackMap u
  let c₀ : u' ≫ schemeStackMap b ≅ (j' ≫ a) ≫ s :=
    schemeStackMapCompIso u b (j ≫ k) hp.w ≪≫ (schemeStackMapCompIso j k (j ≫ k) rfl).symm ≪≫
      Bicategory.whiskerLeftIso j' ek.symm ≪≫ (Bicategory.associator j' a s).symm
  have hsw := isTwoCartesian_swap hcart
  obtain ⟨l, ⟨el⟩, ⟨ei⟩⟩ := isTwoCartesian_lift_over_scheme hsw u' (j' ≫ a) c₀
  have hout : IsTwoCartesian (l ≫ r) j' (schemeStackMap b) (a ≫ s) :=
    isTwoCartesian_of_iso_top_bot el.symm ek.symm (schemePullbackIsTwoCartesian hp)
  have hsq : IsTwoCartesian l j' i a :=
    isTwoCartesian_paste_cancel_scheme S (topL := l) (botL := a) rfl rfl hsw hout ei
  obtain ⟨β, hβ⟩ := exists_twoCartesianCell hsq
  exact ⟨C, u, j, k, hj, hp, l, β, ⟨el⟩, isRepresentableWith_fst_of_isTwoCartesian hsq A.isSmooth,
    isRepresentableWith_fst_of_isTwoCartesian hsq A.isSurjective, hβ⟩

/-- The cotangent complexes over a square that is 2-Cartesian for a cell and over its composite with a
smooth map of the base. The pullback of the fibre of `L_{M/D} ⟶ L_{M/B'}` along the flat base change is
the pullback of the cotangent complex of the map of the schemes. -/
theorem cotangentFibre_iso_of_square
    {M N B' D : StackInGroupoids.{0}} {C W : Scheme.{0}} (j : C ⟶ W) [Smooth j]
    (hM : IsDeligneMumford M) (hN : IsDeligneMumford N) (hD : IsAlgebraicStack D)
    (hB' : IsAlgebraicStack B') {p₁ : St[M] ⟶ St[D]} {p₂ : St[M] ⟶ St[B']} (i : St[B'] ⟶ St[D])
    (e : 𝟙 St[M] ≫ p₁ ≅ p₂ ≫ i) {a : St[schemeStack W] ⟶ St[D]} {l : St[schemeStack C] ⟶ St[B']}
    (β : l ≫ i ≅ (show St[schemeStack C] ⟶ St[schemeStack W] from schemeStackMap j) ≫ a)
    {n : St[N] ⟶ St[M]} {σ : St[N] ⟶ St[schemeStack C]} (e' : n ≫ p₂ ≅ σ ≫ l)
    (ha : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) a)
    (hl : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) l)
    (hβ : IsTwoCartesianWithCell (F := B') (X := D) (F' := schemeStack C) (X' := schemeStack W)
      i a l (schemeStackMap j) β)
    (he' : IsTwoCartesianWithCell (F := M) (X := B') (F' := N) (X' := schemeStack C) p₂ l n σ e')
    (I : RelativeDmCotangentPresentation p₁) (J : RelativeDmCotangentPresentation p₂)
    {Z : DerivedCategory (DifferentialStackModules M)}
    {z : Z ⟶ I.cotangentObject hM hD} {w : J.cotangentObject hM hB' ⟶ Z⟦(1 : ℤ)⟧}
    (hT : Triangle.mk z ((dmDerivedPullbackIdentityIso M hM).inv.app (I.cotangentObject hM hD) ≫
      (RelativeDmCotangentDescent hM hM hD hB' p₁ p₂ (𝟙 _) i e I J).val) w ∈ distTriang _) :
    Nonempty ((dmStackDerivedPullback n hM hN).obj Z ≅ (dmStackDerivedPullback σ dm(C) hN).obj
      ((DerivedCategory.singleFunctor _ 0).obj (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap j) dm(W) dm(C)).structureMap).1)) := by
  let j' : St[schemeStack C] ⟶ St[schemeStack W] := schemeStackMap j
  let R := ((α_ n (𝟙 St[M]) p₁) ≪≫ Bicategory.whiskerLeftIso n e ≪≫
        (α_ n p₂ i).symm ≪≫ Bicategory.whiskerRightIso e' i ≪≫ α_ σ l i) ≪≫
        Bicategory.whiskerLeftIso σ β
  let d : n ≫ p₁ ≅ (σ ≫ j') ≫ a :=
    (Bicategory.whiskerRightIso (ρ_ n) p₁).symm ≪≫ R ≪≫ (α_ σ j' a).symm
  have coh := unit_square_cell n p₁ σ j' a d
  have hR : Bicategory.whiskerRightIso (ρ_ n) p₁ ≪≫ d ≪≫ α_ σ j' a = R := by
    simp only [d, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.symm_self_id, Iso.trans_refl]
  have hd : IsTwoCartesianWithCell (F := M) (X := D) (F' := N) (X' := schemeStack W)
      p₁ a n (σ ≫ j') d := by
    refine isTwoCartesianWithCell_paste he' hβ ((λ_ p₁).symm ≪≫ e) d fun V x => ?_
    exact cancel_units (cellAt e.hom V ((n.app V).toFunctor.obj x))
      ((i.app V).toFunctor.map (cellAt e'.hom V x)) (cellAt β.hom V ((σ.app V).toFunctor.obj x))
      _ ((p₁.app V).toFunctor.map_id _)
  let G : RelativeDmCotangentPresentation (X := N) (S := schemeStack W) (σ ≫ j') :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hN dm(W).isAlgebraicStack (schemeStackSmoothAtlas W)
  let H : RelativeDmCotangentPresentation (X := N) (S := schemeStack C) σ :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hN dm(C).isAlgebraicStack (schemeStackSmoothAtlas C)
  have cube := verticalCotangentCube hM hN hD hB' dm(W).isAlgebraicStack dm(C).isAlgebraicStack
    e e' d (λ_ (σ ≫ j')) β (coh.trans hR) I J G H
  have i₁ := isIso_cotangentDescent_of_withCell hM hN hD dm(W).isAlgebraicStack p₁ (σ ≫ j') a n
    ha d hd I G
  have i₂ := isIso_cotangentDescent_of_withCell hM hN hB' dm(C).isAlgebraicStack p₂ σ l n
    hl e' he' J H
  obtain ⟨a₂, w₂, tr⟩ := verticalSmoothModuliTriangle hN dm(C) dm(W) σ j (σ ≫ j') G H (λ_ (σ ≫ j'))
  obtain ⟨⟨cs, tri⟩, -⟩ := dmStackDerivedPullback_isTriangulated_isLE n hM hN
  exact fibreIso_of_mapped_triangle (dmStackDerivedPullback n hM hN) ⟨cs, tri⟩ hT tr _ _ i₁ i₂ cube

/-- Let `i : B' ⟶ D` be the base change of a smooth map of schemes `b : B ⟶ S`, and let `M ⟶ B'` be a map
from a Deligne–Mumford stack. The fibre of `L_{M/D} ⟶ L_{M/B'}` becomes the pullback of the cotangent
complex of `b` after a smooth surjective base change of `M`. -/
theorem exists_smoothCover_cotangentFibre
    {M B' D : StackInGroupoids.{0}} {B S : Scheme.{0}} (b : B ⟶ S) [Smooth b]
    (hM : IsDeligneMumford M) (hD : IsAlgebraicStack D) (hB' : IsAlgebraicStack B')
    {p₁ : St[M] ⟶ St[D]} {p₂ : St[M] ⟶ St[B']} (i : St[B'] ⟶ St[D])
    (e : 𝟙 St[M] ≫ p₁ ≅ p₂ ≫ i)
    (r : St[B'] ⟶ St[schemeStack B]) (s : St[D] ⟶ St[schemeStack S])
    (hcart : IsTwoCartesian i r s (schemeStackMap b))
    (v : St[M] ⟶ St[schemeStack B]) (hv : Nonempty (v ≅ p₂ ≫ r))
    (I : RelativeDmCotangentPresentation p₁) (J : RelativeDmCotangentPresentation p₂)
    {Z : DerivedCategory (DifferentialStackModules M)}
    {a : Z ⟶ I.cotangentObject hM hD} {w : J.cotangentObject hM hB' ⟶ Z⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a ((dmDerivedPullbackIdentityIso M hM).inv.app (I.cotangentObject hM hD) ≫
      (RelativeDmCotangentDescent hM hM hD hB' p₁ p₂ (𝟙 _) i e I J).val) w ∈ distTriang _) :
    ∃ (N : StackInGroupoids.{0}) (hN : IsDeligneMumford N) (n : St[N] ⟶ St[M]),
      IsRepresentableWith (HoldsViaSome @Smooth) n ∧
      IsRepresentableWith (HoldsViaSome @Surjective) n ∧
      Nonempty ((dmStackDerivedPullback n hM hN).obj Z ≅ (dmStackDerivedPullback n hM hN).obj
        ((dmStackDerivedPullback v dm(B) hM).obj
          (dmEtaleCotangentComplex (schemeStackMap b) dm(B) dm(S)))) := by
  obtain ⟨C, u, j, k, hj, hp, l, β, ⟨el⟩, hls, hlj, hβ⟩ :=
    exists_schemeAtlas_baseChange b i r s hcart I.base
  have hlr : IsRepresentableWith (fun _ _ _ => True) l := ⟨hls.1, hls.2.1, fun T t =>
    (hls.2.2 T t).imp fun _ _ => trivial⟩
  let N := twoFibreProductStack p₂ l
  have hN : IsDeligneMumford N := twoFibreProductStack_isDeligneMumford p₂ l hM hB'
    dm(C).isAlgebraicStack hlr
  let n : St[N] ⟶ St[M] := TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₂ l
  let σ : St[N] ⟶ St[schemeStack C] := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₂ l
  let e' : n ≫ p₂ ≅ σ ≫ l := twoFibreProductComm p₂ l
  refine ⟨N, hN, n, twoFibreProductFst_isRepresentableWith (X' := M) (S' := B')
    (F' := schemeStack C) p₂ l hls, twoFibreProductFst_isRepresentableWith (X' := M) (S' := B')
    (F' := schemeStack C) p₂ l hlj, ?_⟩
  obtain ⟨z⟩ := cotangentFibre_iso_of_square j hM hN hD hB' i e β e'
    (isRepresentableWith_flat_of_smooth I.base.isSmooth) (isRepresentableWith_flat_of_smooth hls)
    hβ (nodeProductCell p₂ l) I J hT
  obtain ⟨o⟩ := differentials_iso_dmEtaleCotangentComplex j
  obtain ⟨bc⟩ := dmEtaleCotangentComplex_baseChange_of_smooth hp
  obtain ⟨hv⟩ := hv
  let cell : n ≫ v ≅ σ ≫ schemeStackMap u := Bicategory.whiskerLeftIso n hv ≪≫ (α_ n p₂ r).symm ≪≫
    Bicategory.whiskerRightIso e' r ≪≫ α_ σ l r ≪≫ Bicategory.whiskerLeftIso σ el
  let sq := dmDerivedPullbackSquareOfTwoCell v n (schemeStackMap u) σ cell dm(B) hM dm(C) hN
  exact ⟨z ≪≫ (dmStackDerivedPullback σ dm(C) hN).mapIso (o ≪≫ bc.symm) ≪≫ (sq.app _).symm⟩

end HodgeAtoms.Stack
