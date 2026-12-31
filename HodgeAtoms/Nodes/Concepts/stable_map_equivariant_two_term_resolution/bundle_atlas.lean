module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.class_model
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.curve_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
public import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.target_action_first_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.marked_lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.degree_first.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.fine_universal.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pair_atlas.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack MonoidalCategory
open scoped MonObj Bicategory
namespace HodgeAtoms
local notation "Base" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- The product of two general linear groups over the complex point is affine and smooth over the base. -/
theorem frameGeneralLinearPair (r s : ℕ) :
    let G := (TauCeti.GeneralLinear.groupScheme ℂ r).X
    let H := (TauCeti.GeneralLinear.groupScheme ℂ s).X
    IsAffineHom (G ⊗ H).hom ∧ Smooth (G ⊗ H).hom := by
  intro G H
  have key (n : ℕ) : IsAffineHom (TauCeti.GeneralLinear.groupScheme ℂ n).X.hom ∧
      Smooth (TauCeti.GeneralLinear.groupScheme ℂ n).X.hom := by
    have h1 : Algebra.Smooth ℂ (TauCeti.GeneralLinear.CoordinateRing ℂ n) :=
      Algebra.Smooth.comp ℂ (MvPolynomial (Fin n × Fin n) ℂ) _
    have h2 : Smooth (Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (TauCeti.GeneralLinear.CoordinateRing ℂ n)))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.smooth_algebraMap.mpr h1
    rw [TauCeti.GeneralLinear.groupScheme_X_hom]
    exact ⟨inferInstance,inferInstance⟩
  obtain ⟨a,b⟩ := key r
  obtain ⟨c,d⟩ := key s
  have : IsAffineHom (pullback.fst G.hom H.hom) := MorphismProperty.pullback_fst _ _ c
  rw [Over.tensorObj_hom]
  exact ⟨inferInstance,inferInstance⟩

variable {Y : Over Base} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
    letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
    HodgeAtoms.IsVeryAmple K (pullback Y.hom s)
      ((InvertibleSheaf.pullback (pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} {pol : StableMapPolarizationData Y H hH n d hd}
  [(stableMapPolarizationDegreeProperty Y H n d).IsClosedUnderMapObj]
  {P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty} [P.IsClosedUnderMapObj]
  (hp : ∀ S (x : P.fullsubcategory.obj ⟨op S⟩), (stableMapObjectProperty Y.hom n).prop ⟨op S⟩ x.obj)
  (hq : ∀ S (x : P.fullsubcategory.obj ⟨op S⟩),
    (stableMapPolarizationDegreeProperty Y H n d).prop ⟨op S⟩ ⟨x.obj,hp S x⟩)
  (T : Grp (Over Base)) [ModObj T.X Y]
  (ha : ∀ U (g : (yonedaGrp.obj T).obj (op U)) (X : MarkedMapObject Y.hom U.hom n),
    P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n U g).obj X))

include hp hq in
/-- The two linearized bundles on marked maps produce the equivariant classifying square on any substack cut out on the first frame scheme by an affine map, provided affine tests trivializing the second bundle there are quasi-affine. -/
theorem frameAtlasFromBundles (D : FineModuliSchemeOfFramedStableMapsData Y H hH n d hd pol)
    (s r : ℕ) (L : FrameModuleLift T.X (MarkedLineSystem.ofPolarization pol).directImage)
    (N : FrameModuleLift T.X (secondBundle pol s r))
    (hG : ∀ X : (Over Base)ᵒᵖ, IsGroupoid (P.fullsubcategory.obj ⟨X⟩))
    (hs : P.fullsubcategory.IsStack (Scheme.fppfTopology.over Base))
    (a : DmStackGroupAction (G := T.X) (StackOver.ofSlice _ hG hs).X (StackOver.ofSlice _ hG hs).toBase)
    (eq : a.smul = sliceExtensionActionMorphism hG hs (restrictMarkedMapStrictSliceAction T Y
      (TargetPresheafAction.ofModObj T Y) n P ha))
    {U : Over Base} (m : U ⟶ D.P) [IsAffineHom m.left]
    (hm : P.prop ⟨op U⟩ ((markedMapPull Y.hom n m).obj D.u_univ))
    (factor : ∀ (S : Over Base) (x : P.fullsubcategory.obj ⟨op S⟩) (p : S ⟶ D.P),
      ((markedMapPull Y.hom n p).obj D.u_univ ⟶ x.obj) → ∃! l : S ⟶ U, l ≫ m = p)
    (quasi : ∀ (V : Over Base) (p : V ⟶ D.P), IsAffineHom p.left →
      Nonempty (SheafOfModules.free (R := V.left.ringCatSheaf)
        (ULift.{0} (Fin (r * (s * (3 * d + n - 2 + d)) + 1 + n))) ≅
          (Scheme.Modules.pullback p.left).obj ((secondBundle pol s r).obj D.P D.u_univ)) →
      V.left.IsQuasiAffine) :
    let M := StackOver.ofSlice P.fullsubcategory hG hs
    ∃ p : SmoothAtlas M.X.toSchPseudofunctor, p.U.IsQuasiAffine ∧
      IsRepresentableWith affineOverTest p.map ∧
      Nonempty (EquivariantFrameClassifyingMap (M := M) a p) := by
  let Q := stableMapPolarizationDegreeProperty Y H n d
  let F := Q.fullsubcategory
  let E := (MarkedLineSystem.ofPolarization pol).directImage
  let J := secondBundle pol s r
  let i := 3*d+n-1
  let j := r * (s * (3 * d + n - 2 + d)) + 1 + n
  let hE := isBaseChangeOn_directImage_ofPolarization pol
  let hJ := isBaseChangeOn_secondBundle pol s r
  let A := E.frames hE (ULift.{0} (Fin i))
  let B := J.frames hJ (ULift.{0} (Fin j))
  let u : F.obj ⟨op D.P⟩ := ⟨⟨D.u_univ,D.u_univ_stable⟩,fun K _ _ z => D.u_univ_degree K z⟩
  let x : P.fullsubcategory.obj ⟨op U⟩ := ⟨(markedMapPull Y.hom n m).obj D.u_univ,hm⟩
  obtain ⟨φ,hφ,hφ'⟩ := frameFineUniversal D
  obtain ⟨v,hv,hr⟩ := frameDegreeFirst hp hq A m u φ hφ hφ' hm factor
  obtain ⟨V,b,hb,ψ,hψ⟩ := exists_affine_scheme_of_secondBundle_frames pol s r
    ((F.map m.op.toLoc).toFunctor.obj u)
  have hu : V.left.IsQuasiAffine := by
    have hh : IsAffineHom (b ≫ m).left := by change IsAffineHom (b.left ≫ m.left); infer_instance
    apply quasi V (b ≫ m) hh
    let w := B.push ((F.mapComp m.op.toLoc b.op.toLoc).inv.toNatTrans.app u) ψ
    exact ⟨(J.frameEquiv hJ (X := (F.map (b ≫ m).op.toLoc).toFunctor.obj u) w) ≪≫
      (@asIso _ _ _ _ (J.map (.ofPull (b ≫ m) D.u_univ)) (hJ.isIso_map _ u)).symm⟩
  obtain ⟨w,hw⟩ := frameDegreeSecond hp hq B b x ψ hψ
  let X := frameDegreeBasis hp hq A (E.frameAction hE i)
  let Z := frameDegreeBasis hp hq B (J.frameAction hJ j)
  obtain ⟨R⟩ := frameTransportOnTotal _ X hG
  obtain ⟨R'⟩ := frameTransportOnTotal _ Z hG
  obtain ⟨W⟩ := frameMarkedLift hp hq T ha E hE i L R
  obtain ⟨W'⟩ := frameMarkedLift hp hq T ha J hJ j N R'
  obtain ⟨aff,sm⟩ := frameGeneralLinearPair i j
  exact frameAtlasFromPair P.fullsubcategory hG _ a eq hu _ _ X Z W W' b x v w hv hr hw
    (frameDegreeLocal hp hq A (exists_frame_directImage_ofPolarization pol))
    (frameDegreeLocal hp hq B (exists_frame_secondBundle pol s r))

end HodgeAtoms
