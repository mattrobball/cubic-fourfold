module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_atlas_coaction
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.etale_object_quasi_compact_of_compact_points
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms

open CartesianMonoidalCategory
open scoped MonObj
attribute [local instance] FrameChartAlgebraData.cr FrameChartAlgebraData.alg

set_option backward.isDefEq.respectTransparency false in
/-- Invariant affine projections and equivariant restriction maps give chart algebra data on a module sheaf. A product decomposition over a chart identifies the coordinate action with comultiplication. -/
theorem frameCoordinateDataOfActions {K : Type} [Field K]
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {I : Type*} (V : I → C) (X : SheafOfModules.{1} R)
    (A : I → Scheme.{0}) [∀ i, IsAffine (A i)]
    (G : Grp (Over (Spec (CommRingCat.of K)))) [IsAffineHom G.X.hom]
    (b : ∀ i, A i ⟶ Spec (CommRingCat.of K))
    (W : I → Over (Spec (CommRingCat.of K))) (π : ∀ i, W i ⟶ Over.mk (b i))
    [∀ i, ModObj G.X (W i)] [∀ i, IsAffineHom (π i).left]
    (r : ∀ i, R.obj.obj (op (V i)) → Γ(A i, ⊤))
    (E : ∀ i, X.val.obj (op (V i)) ≃+ Γ((W i).left, ⊤))
    (hover : ∀ i, γ[G.X,W i] ≫ π i = snd G.X (W i) ≫ π i)
    (hsc : ∀ i (c : R.obj.obj (op (V i))) x, E i (c • x) = (π i).left.appTop.hom (r i c) * E i x)
    (hchange : ∀ i j (f : V i ⟶ V j), ∃ u : W i ⟶ W j, IsModHom G.X u ∧
      ∀ x, E i (X.val.map f.op x) = u.left.appTop.hom (E j x)) :
    ∃ (D : FrameChartAlgebraData K V X) (p : ∀ i, Γ(A i, ⊤) →+* D.B i),
      (∀ i c, D.scalar i c = p i (r i c)) ∧
      (∀ i x c, E i x = (π i).left.appTop.hom c → D.E i x = p i c) ∧
      (∀ i (w : G.X ⊗ Over.mk (b i) ≅ W i), w.hom ≫ π i = snd G.X (Over.mk (b i)) →
        @IsModHom _ _ _ _ _ _ G.X _ _ (W i) (TauCeti.freeModObj G.X (Over.mk (b i))) _ w.hom →
        ∃ (_ : Algebra K Γ(A i, ⊤)) (b : D.B i ≃ₐ[K] D.H ⊗[K] Γ(A i, ⊤)),
          (∀ c, b (p i c) = 1 ⊗ₜ[K] c) ∧
          ∀ x, Algebra.TensorProduct.map (AlgHom.id K D.H) b.toAlgHom (D.θ i x) =
            (TensorProduct.assoc K D.H D.H Γ(A i, ⊤)) (Algebra.TensorProduct.map
              (Bialgebra.comulAlgHom K D.H) (AlgHom.id K _) (b x))) := by
  have hbase (i : I) : IsAffine (Over.mk (b i)).left := inferInstanceAs (IsAffine (A i))
  have hw (i : I) : IsAffine (W i).left := isAffine_of_isAffineHom (π i).left
  let B (i : I) : Type := Γ((W i).left, ⊤)
  let alg : ∀ i, Algebra K (B i) := fun i =>
    ((W i).hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
  obtain ⟨H,θ,hn,hb,hreg⟩ := frameTorsorCoordinateAlgebraOverBase G W
  have hmap (i j : I) (f : V i ⟶ V j) : ∃ g : B j →ₐ[K] B i,
      (∀ x, E i (X.val.map f.op x) = g (E j x)) ∧
      ∀ x, θ i (g x) = Algebra.TensorProduct.map (AlgHom.id K H) g (θ j x) := by
    obtain ⟨u,he,hu⟩ := hchange i j f
    obtain ⟨g,hg,hθ⟩ := hn i j u
    refine ⟨g,fun x => (hu x).trans ?_,hθ⟩
    exact DFunLike.congr_fun hg.symm _
  let D : FrameChartAlgebraData K V X :=
    { H := H
      B := B
      cr := fun i => inferInstance
      alg := alg
      θ := θ
      E := E
      scalar := fun i c => (π i).left.appTop.hom (r i c)
      smul := hsc
      invariant := fun i c => hb i (Over.mk (b i)) (π i) (hover i) (r i c)
      change := hmap }
  refine ⟨D,fun i => (π i).left.appTop.hom,fun i c => rfl,fun i x c h => h,?_⟩
  intro i w hw he
  let algU : Algebra K Γ(A i, ⊤) :=
    ((b i).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra
  exact ⟨algU,hreg i (Over.mk (b i)) (π i) w hw he⟩

set_option backward.isDefEq.respectTransparency false in
/-- Functions on the atlas charts carry compatible coordinate algebra maps fixing the base. Each chart with an atlas lift identifies the action with comultiplication. -/
theorem frameAtlasCoordinateMaps {K : Type} [Field K] {M : StackOver (Spec (CommRingCat.of K))}
    (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of K))} [GrpObj T] {a : DmStackGroupAction (G := T) M.X M.toBase}
    {p : SmoothAtlas M.X.toSchPseudofunctor}
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {I : Type*} (A : I → Scheme.{0}) [∀ i, IsAffine (A i)]
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) M.X)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i)) :
    letI := fr.aff
    letI := fr.sm
    let V (i : I) : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj (A i), v i, hv i⟩
    let O := structureSheafCommRing M.X.toSchPseudofunctor
    let hP := schemeStack_isDeligneMumford p.U
    let φ := inducedEtaleRingedToposMorphism p.map hM hP
    let X : SheafOfModules.{1} (ringCatSheaf O) := (moduleDirectImage φ).obj (SheafOfModules.unit (ringCatSheaf
      (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor)))
    ∃ (D : FrameChartAlgebraData (R := ringCatSheaf O) K V X)
      (r : ∀ i, O.obj.obj (op (V i)) ≃+* Γ(A i, ⊤))
      (π : ∀ i, Γ(A i, ⊤) →+* D.B i),
      (∀ i c, D.scalar i c = π i (r i c)) ∧
      (∀ i x, D.E i ((moduleDirectImageLaxMonoidalEpsilon φ).val.app (op (V i)) x) = π i (r i x)) ∧
      (∀ i (s : A i ⟶ p.U),
        ((p.map.app ⟨op (A i)⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅
          ((v i).app ⟨op (A i)⟩).toFunctor.obj ⟨⟨𝟙 (A i)⟩⟩) →
        ∃ (_ : Algebra K Γ(A i, ⊤)) (b : D.B i ≃ₐ[K] D.H ⊗[K] Γ(A i, ⊤)),
          (∀ c, b (π i c) = 1 ⊗ₜ[K] c) ∧
          ∀ x, Algebra.TensorProduct.map (AlgHom.id K D.H) b.toAlgHom (D.θ i x) =
            (TensorProduct.assoc K D.H D.H Γ(A i, ⊤)) (Algebra.TensorProduct.map
              (Bialgebra.comulAlgHom K D.H) (AlgHom.id K _) (b x))) := by
  have := fr.aff
  have := fr.sm
  intro V O hP φ X
  obtain ⟨G,hG,b,W,π,act,r,E,ha,hover,ht,hsc,hunit,hchange⟩ :=
    frameAtlasActionsOverBase hM fr A v hv
  obtain ⟨D,P,hc,hε,hreg⟩ := frameCoordinateDataOfActions (R := ringCatSheaf O)
    V X A G b W π (fun i c => r i c) E hover hsc (by
      intro i j f
      obtain ⟨u,_,_,_,he,_,hu⟩ := hchange i j f
      exact ⟨u,he,hu⟩)
  refine ⟨D,r,P,hc,fun i x => hε i _ _ (hunit i x),?_⟩
  intro i σ hσ
  obtain ⟨w,hw,he⟩ := ht i σ hσ
  exact hreg i w hw he

/-- A functor of vector space tensors with section coordinates, their restriction and scalar laws, and the two maps induced by the coordinate algebra action. -/
structure FrameChartTensorData {K : Type} [Field K]
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {I : Type*} {V : I → C} {X : SheafOfModules.{1} R}
    (D : FrameChartAlgebraData K V X) where
  N : ModuleCat.{0} K ⥤ SheafOfModules.{1} R
  e : ∀ Z i, (N.obj Z).val.obj (op (V i)) ≃+ (Z ⊗[K] D.B i)
  map : ∀ Z W (f : Z ⟶ W) i x, e W i ((N.map f).val.app (op (V i)) x) =
    f.hom.rTensor (D.B i) (e Z i x)
  restrict : ∀ i j (f : V i ⟶ V j) (g : D.B j →ₗ[K] D.B i),
    (∀ x, D.E i (X.val.map f.op x) = g (D.E j x)) →
    ∀ Z x, e Z i ((N.obj Z).val.map f.op x) = g.lTensor Z (e Z j x)
  smul : ∀ i (c : R.obj.obj (op (V i))) (g : D.B i →ₗ[K] D.B i),
    (∀ x, D.E i (c • x) = g (D.E i x)) →
    ∀ Z x, e Z i (c • x) = g.lTensor Z (e Z i x)
  coact : X ⟶ N.obj (ModuleCat.of K D.H)
  δ : N ⟶ tensorRight (ModuleCat.of K D.H) ⋙ N
  coact_app : ∀ i x, e (ModuleCat.of K D.H) i (coact.val.app (op (V i)) x) = D.θ i (D.E i x)
  δ_app : ∀ Z i x, e ((tensorRight (ModuleCat.of K D.H)).obj Z) i ((δ.app Z).val.app (op (V i)) x) =
    (TensorProduct.assoc K Z D.H (D.B i)).symm ((D.θ i).toLinearMap.lTensor Z (e Z i x))

/-- A quasi-compact covering family with coordinate algebra data admits compatible vector space tensors and coaction maps. -/
theorem frameChartTensorDataExists {K : Type} [Field K]
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {I : Type*} {V : I → C} {X : SheafOfModules.{1} R}
    [(inducedFunctor V).IsCoverDense J] [HasCoproducts.{0} (SheafOfModules.{1} R)]
    (hu : ∀ i, Stacks.CategoryTheory.GrothendieckTopology.IsQuasiCompactObject J (V i))
    (D : FrameChartAlgebraData K V X) : Nonempty (FrameChartTensorData D) := by
  obtain ⟨N,e,hm,hr,hs,c,δ,hc,hδ⟩ := frameTensorFromAlgebras V hu D
  exact ⟨⟨N,e,hm,hr,hs,c,δ,hc,hδ⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The direct image of the frame atlas structure module carries a coordinate coaction and functorial vector space tensors on any covering family of affine scheme charts. Each atlas lift identifies its coaction with comultiplication. -/
theorem frameAtlasCoaction {K : Type} [Field K] {M : StackOver (Spec (CommRingCat.of K))}
    (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of K))} [GrpObj T] {a : DmStackGroupAction (G := T) M.X M.toBase}
    {p : SmoothAtlas M.X.toSchPseudofunctor}
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {I : Type*} (A : I → Scheme.{0}) [∀ i, IsAffine (A i)]
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) M.X)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i)) :
    letI := fr.aff
    letI := fr.sm
    let V (i : I) : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj (A i), v i, hv i⟩
    let O := structureSheafCommRing M.X.toSchPseudofunctor
    let hP := schemeStack_isDeligneMumford p.U
    let φ := inducedEtaleRingedToposMorphism p.map hM hP
    let X : SheafOfModules.{1} (ringCatSheaf O) := (moduleDirectImage φ).obj (SheafOfModules.unit (ringCatSheaf
      (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor)))
    (∀ (U : Scheme.{0}) [IsAffine U] (w : StackInGroupoids.Hom (schemeStack U) M.X)
      (hw : IsRepresentableWith (HoldsViaSome @Etale) w),
        ∃ i, V i = ⟨AlgSpace.ofScheme.obj U, w, hw⟩) →
    ∃ (D : FrameChartAlgebraData (R := ringCatSheaf O) K V X)
      (r : ∀ i, O.obj.obj (op (V i)) ≃+* Γ(A i, ⊤))
      (π : ∀ i, Γ(A i, ⊤) →+* D.B i),
      (∀ i c, D.scalar i c = π i (r i c)) ∧
      (∀ i x, D.E i ((moduleDirectImageLaxMonoidalEpsilon φ).val.app (op (V i)) x) = π i (r i x)) ∧
      (∀ i (s : A i ⟶ p.U),
        ((p.map.app ⟨op (A i)⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅
          ((v i).app ⟨op (A i)⟩).toFunctor.obj ⟨⟨𝟙 (A i)⟩⟩) →
        ∃ (_ : Algebra K Γ(A i, ⊤)) (b : D.B i ≃ₐ[K] D.H ⊗[K] Γ(A i, ⊤)),
          (∀ c, b (π i c) = 1 ⊗ₜ[K] c) ∧
          ∀ x, Algebra.TensorProduct.map (AlgHom.id K D.H) b.toAlgHom (D.θ i x) =
            (TensorProduct.assoc K D.H D.H Γ(A i, ⊤)) (Algebra.TensorProduct.map
              (Bialgebra.comulAlgHom K D.H) (AlgHom.id K _) (b x))) ∧
      Nonempty (FrameChartTensorData D) := by
  have := fr.aff
  have := fr.sm
  intro V O hP φ X hcov
  have : (inducedFunctor V).IsCoverDense (etaleTopology M.X.toSchPseudofunctor) :=
    frameAffineCoverDense (M := M.X) V hcov
  have hu (i : I) := etaleObject_isQuasiCompactObject_of_compactScheme
    M.X hM (V i) (A i) inferInstance (Iso.refl _)
  obtain ⟨D,r,π,hc,he,ht⟩ := frameAtlasCoordinateMaps hM fr A v hv
  exact ⟨D,r,π,hc,he,ht,frameChartTensorDataExists hu D⟩

end HodgeAtoms
