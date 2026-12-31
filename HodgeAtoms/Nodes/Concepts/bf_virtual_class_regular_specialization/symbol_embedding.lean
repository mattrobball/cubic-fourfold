module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_base
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.projection_of_pushout
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.embed_chart
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

set_option backward.isDefEq.respectTransparency false in
/-- The affine graded chart of the deformed cycle maps into the product
chart by the canonical base change algebra. This square represents the
embedding under a graded pushout on the target and a flat source refinement. -/
theorem regularSpecialization_symbolEmbedding
    {U T U₀ T₀ : Scheme.{0}} [IsAffine T] [IsAffine T₀]
    {i : U ⟶ T} {i₀ : U₀ ⟶ T₀}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i₀]
    {h : U ⟶ U₀} {r : T ⟶ T₀} (sq : IsPullback i h r i₀)
    (s : i.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (s₀ : i₀.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace i₀.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s) (hs₀ : IsCanonicalDeformationSpecialFibre i₀ s₀)
    {C N : StackInGroupoids.{0}} {e : StackInGroupoids.Hom C N}
    {c : StackInGroupoids.Hom (schemeStack i.normalCone) C}
    {V : Scheme.{0}} (n : StackInGroupoids.Hom (schemeStack V) N) (v : V ⟶ U)
    (x : V ⟶ i₀.normalCone) (δ : i.normalCone ⟶ V)
    (pv : IsPullback x v i₀.normalConeToBase h)
    (dx : δ ≫ x = Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _)
    (dv : δ ≫ v = i.normalConeToBase) (cart : IsTwoCartesian c (schemeStackMap δ) e n)
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)
    (g : Γ(T₀, ⊤) →+* R) (f : Γ(T, ⊤) →+* S) (ff : f.Flat)
    (w : f.comp r.appTop.hom = (algebraMap R S).comp g) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    let J := i.ker.ideal ⟨⊤, isAffineOpen_top T⟩
    let I₀ := i₀.ker.ideal ⟨⊤, isAffineOpen_top T₀⟩
    let L := I.map (algebraMap R S)
    let B := Spec (.of (I.AssociatedGraded ⊗[R] S))
    let d : Spec (.of L.AssociatedGraded) ⟶ B :=
      Spec.map (CommRingCat.ofHom ((normalConeBaseChangeAlgebra S I).toRingHom.comp
        (Algebra.TensorProduct.comm R I.AssociatedGraded S).toRingHom))
    let b : B ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    ∀ (_ : I₀ ≤ J.comap r.appTop.hom) (hg : I₀ ≤ I.comap g)
      (_ : IsPushout
      (CommRingCat.ofHom (algebraMap Γ(T₀, ⊤) I₀.AssociatedGraded) :
        CommRingCat.of Γ(T₀, ⊤) ⟶ CommRingCat.of I₀.AssociatedGraded) (CommRingCat.ofHom g)
      (CommRingCat.ofHom (Ideal.AssociatedGraded.map g hg))
      (CommRingCat.ofHom (algebraMap R I.AssociatedGraded) :
        CommRingCat.of R ⟶ CommRingCat.of I.AssociatedGraded))
      (_ : L = J.map f)
      (hf : J ≤ L.comap f) (l : Spec (.of L.AssociatedGraded) ⟶ i.normalCone)
      (_ : l ≫ normalConeAmbientComparison i =
        Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f hf)) ≫ G.cover.f ⟨⊤, isAffineOpen_top T⟩),
      ∃ z : B ⟶ V, IsPullback z b (v ≫ i) (Spec.map (CommRingCat.ofHom f) ≫ T.isoSpec.inv) ∧
        z ≫ x ≫ s₀ =
          (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : I.AssociatedGraded →+* I.AssociatedGraded ⊗[R] S)) ≫
            Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map g hg))) ≫
          Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol I₀).toRingHom : CommRingCat.of (extendedReesAlgebra I₀) ⟶ CommRingCat.of I₀.AssociatedGraded) ≫
            (Scheme.AffineZariskiSite.relativeGluingData
              (Scheme.IdealSheafData.extReesStructureMap_coequifibered i₀.ker)).cover.f
              ⟨⊤, isAffineOpen_top T₀⟩ ∧
        IsTwoCartesian ((schemeStackMap l).vcomp c) (schemeStackMap d) e ((schemeStackMap z).vcomp n) := by
  intro J I₀ L B d b G hr hg push ef hf l hl
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  obtain ⟨a, ha, sa, ba, ma⟩ := regularSpecialization_gradedBase i s hs
  obtain ⟨a₀, -, sa₀, ba₀, -⟩ := regularSpecialization_gradedBase i₀ s₀ hs₀
  have cmp := regularSpecialization_gradedConeMap sq s s₀ hs hs₀ a a₀ sa sa₀ hr
  obtain ⟨pt, dt, db⟩ := regularSpecialization_productProjectionOfPushout I₀ J I r.appTop.hom g f hr hg push w hf
  let t : B ⟶ Spec (.of I₀.AssociatedGraded) :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : I.AssociatedGraded →+* I.AssociatedGraded ⊗[R] S)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map g hg))
  let u := Spec.map (CommRingCat.ofHom f) ≫ T.isoSpec.inv
  let p : Spec (.of L.AssociatedGraded) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom (algebraMap S L.AssociatedGraded))
  let y : Spec (.of L.AssociatedGraded) ⟶ Spec (.of J.AssociatedGraded) :=
    Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f hf))
  have ly : l = y ≫ a.hom := by
    apply (cancel_mono (normalConeAmbientComparison i)).mp
    rw [Category.assoc, ha]
    exact hl
  have pl : IsPullback l p (i.normalConeToBase ≫ i) u := by
    have py := isPullback_SpecMap_of_isPushout _ _ _ _ (regularSpecialization_gradedPushout J L f ff ef hf)
    refine py.of_iso (Iso.refl _) a (Iso.refl _) T.isoSpec.symm ?_ ?_ ba.symm ?_
    · rw [Iso.refl_hom, Category.id_comp, ly]
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
    · rw [Iso.refl_hom, Category.id_comp]; rfl
  have pb : IsPullback (t ≫ a₀.hom) b (i₀.normalConeToBase ≫ i₀) (u ≫ r) := by
    refine pt.of_iso (Iso.refl _) a₀ (Iso.refl _) T₀.isoSpec.symm ?_ ?_ ba₀.symm ?_
    · rw [Iso.refl_hom, Category.id_comp]
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
    · rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Category.assoc]
      exact (congrArg (Spec.map (CommRingCat.ofHom f) ≫ ·)
        (Scheme.isoSpec_inv_naturality r)).trans (Category.assoc _ _ _).symm
  have xp := pv.paste_vert sq.flip
  let z := xp.lift (t ≫ a₀.hom) (b ≫ u) (pb.w.trans (Category.assoc _ _ _).symm)
  have zp : IsPullback z b (v ≫ i) u := pb.of_right' xp
  have law : l ≫ δ = d ≫ z := by
    apply xp.hom_ext
    · have zx : z ≫ x = t ≫ a₀.hom := xp.lift_fst _ _ _
      have dd : d ≫ t = y ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map r.appTop.hom hr) : CommRingCat.of I₀.AssociatedGraded ⟶ CommRingCat.of J.AssociatedGraded) := dt
      rw [Category.assoc, dx, ly, Category.assoc, cmp, Category.assoc d, zx,
        ← Category.assoc d, dd, Category.assoc]
    · have zv : z ≫ v ≫ i = b ≫ u := xp.lift_snd _ _ _
      rw [Category.assoc, ← Category.assoc δ, dv, pl.w, Category.assoc d, zv, ← Category.assoc d, db]
  have pd : IsPullback l d δ z := by
    have pp : IsPullback l (d ≫ b) (δ ≫ v ≫ i) u := by
      rw [db, ← Category.assoc, dv]
      exact pl
    exact pp.of_bot law zp
  refine ⟨z, zp, ?_, isTwoCartesian_paste_left cart (schemePullbackIsTwoCartesian pd) rfl rfl⟩
  have zx : z ≫ x = t ≫ a₀.hom := xp.lift_fst _ _ _
  rw [← Category.assoc, zx, Category.assoc, sa₀]
end HodgeAtoms.Stack
