module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_matrices
public import Mathlib.LinearAlgebra.Basis.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Obj

universe u

namespace HodgeAtoms

/-- Sections attached functorially to the objects of the total category of an action: modules over
the functions of the base with semilinear transition maps, and a class of frames which are bases,
are stable under transition maps, exist locally, and detect automorphisms with given label. -/
structure LoopSections {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) where
  /-- The sections attached to an object. -/
  E : A.action.Grothendieck → Type u
  /-- Sections can be added. -/
  [addCommGroup : ∀ P, AddCommGroup (E P)]
  /-- Sections are multiplied by functions of the base. -/
  [module : ∀ P : A.action.Grothendieck, Module Γ(P.base.base.unop.left, ⊤) (E P)]
  /-- The transition map of an arrow. -/
  tr : ∀ {P P' : A.action.Grothendieck}, (P ⟶ P') → E P →+ E P'
  /-- Transition maps are semilinear. -/
  tr_smul : ∀ {P P' : A.action.Grothendieck} (m : P ⟶ P') (r : Γ(P.base.base.unop.left, ⊤))
    (s : E P), tr m (r • s) = m.base.base.unop.left.appTop.hom r • tr m s
  /-- The transition map of an identity. -/
  tr_id : ∀ (P : A.action.Grothendieck) (s : E P), tr (𝟙 P) s = s
  /-- The transition map of a composite. -/
  tr_comp : ∀ {P P' P'' : A.action.Grothendieck} (m : P ⟶ P') (m' : P' ⟶ P'') (s : E P),
    tr (m ≫ m') s = tr m' (tr m s)
  /-- The frames of an object. -/
  IsFrame : ∀ (P : A.action.Grothendieck) {n : ℕ}, (Fin n → E P) → Prop
  /-- A frame is a basis. -/
  frame_basis : ∀ (P : A.action.Grothendieck) {n : ℕ} (e : Fin n → E P), IsFrame P e →
    ∃ b : Module.Basis (Fin n) Γ(P.base.base.unop.left, ⊤) (E P), ∀ i, b i = e i
  /-- Transition maps preserve frames. -/
  frame_tr : ∀ {P P' : A.action.Grothendieck} (m : P ⟶ P') {n : ℕ} (e : Fin n → E P),
    IsFrame P e → IsFrame P' (fun i => tr m (e i))
  /-- Every point of the base has a neighbourhood over which there are frames. -/
  frame_local : ∀ (P : A.action.Grothendieck) (y : P.base.base.unop.left),
    ∃ (U : P.base.base.unop.left.Opens) (n : ℕ), y ∈ U ∧
      ∀ (P' : A.action.Grothendieck) (m : P ⟶ P'),
        (∃ k : P'.base.base.unop.left ⟶ U.toScheme, k ≫ U.ι = m.base.base.unop.left) →
          ∃ e : Fin n → E P', IsFrame P' e
  /-- An automorphism with given label is determined by its effect on a frame. -/
  rigid : ∀ (P : A.action.Grothendieck) {n : ℕ} (e : Fin n → E P), IsFrame P e →
    ∀ m m' : P ⟶ P, m.base.base = 𝟙 _ → m.base = m'.base →
      (∀ i, tr m (e i) = tr m' (e i)) → m = m'

attribute [instance] LoopSections.addCommGroup LoopSections.module

namespace LoopSections
variable {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val} (L : LoopSections A)

/-- The transition map of a vertical arrow is linear. -/
theorem tr_smul_vertical {P : A.action.Grothendieck} (m : P ⟶ P) (hm : m.base.base = 𝟙 _)
    (r : Γ(P.base.base.unop.left, ⊤)) (s : L.E P) : L.tr m (r • s) = r • L.tr m s := by
  rw [L.tr_smul, hm]
  exact congrArg (· • L.tr m s) (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.Hom.id_appTop (X := P.base.base.unop.left))) r)

/-- A frame at the top of a restriction diagram gives a faithful matrix representation of the
loops of the diagram. -/
theorem nonempty_loopMatrices {A₀ : Type u} [CommRing A₀] (b : Spec (CommRingCat.of A₀) ⟶ S)
    (Z : (Over (Spec (CommRingCat.of A₀)))ᵒᵖ ⥤ A.action.Grothendieck)
    (hZ : Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor)
    {n : ℕ} (e : Fin n → L.E (Z.obj (op (Over.mk (𝟙 (Spec (CommRingCat.of A₀)))))))
    (he : L.IsFrame _ e) : Nonempty (LoopMatrices A Z n) := by
  let G := Grothendieck.forget ((yonedaGrp.obj T) ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat) ⋙
    (Over.forget S).op ⋙ Scheme.Γ
  let σ : (Z ⋙ Pseudofunctor.Grothendieck.forget A.action) ⋙ G ≅
      ((Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor) ⋙ G :=
    eqToIso (congrArg (· ⋙ G) hZ)
  let D (R : Type u) [CommRing R] (f : A₀ →+* R) : Over (Spec (CommRingCat.of A₀)) :=
    Over.mk (Spec.map (CommRingCat.ofHom f))
  let ρ (R : Type u) [CommRing R] (f : A₀ →+* R) :
      Γ((Z.obj (op (D R f))).base.base.unop.left, ⊤) ≃+* R :=
    ((show CommRingCat.of Γ((Z.obj (op (D R f))).base.base.unop.left, ⊤) ≅
        CommRingCat.of Γ(Spec (CommRingCat.of R), ⊤) from σ.app (op (D R f))) ≪≫
      Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  have paste {P Q P' Q' V V' : CommRingCat.{u}} (z : P ⟶ P') (s : P ⟶ Q) (s' : P' ⟶ Q')
      (g : Q ⟶ Q') (j : Q ⟶ V) (j' : Q' ⟶ V') (k : V ⟶ V') (h : z ≫ s' = s ≫ g)
      (h' : g ≫ j' = j ≫ k) : z ≫ (s' ≫ j') = (s ≫ j) ≫ k := by
    rw [← Category.assoc, h, Category.assoc, h', Category.assoc]
  have ρnat (R : Type u) [CommRing R] (f : A₀ →+* R) (R' : Type u) [CommRing R']
      (f' : A₀ →+* R') (k : R →+* R') (hk : k.comp f = f') (r) :
      ρ R' f' ((Z.map (affineTestMap f f' k hk).op).base.base.unop.left.appTop.hom r) =
        k (ρ R f r) := by
    have h₀ : (((Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor) ⋙ G).map
        (affineTestMap f f' k hk).op = (Spec.map (CommRingCat.ofHom k)).appTop :=
      congrArg (fun q : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R) => q.appTop)
        (affineTestMap_left f f' k hk)
    have h₁ := (σ.hom.naturality (affineTestMap f f' k hk).op).trans (congrArg (_ ≫ ·) h₀)
    have h₂ := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom k)
    have h₃ : (Z.map (affineTestMap f f' k hk).op).base.base.unop.left.appTop ≫
        (σ.hom.app (op (D R' f')) ≫ (Scheme.ΓSpecIso (CommRingCat.of R')).hom) =
        (σ.hom.app (op (D R f)) ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) ≫
          CommRingCat.ofHom k := paste _ _ _ _ _ _ _ h₁ h₂
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom h₃) r
  let t (R : Type u) [CommRing R] (f : A₀ →+* R) :
      Z.obj (op (Over.mk (𝟙 (Spec (CommRingCat.of A₀))))) ⟶ Z.obj (op (D R f)) :=
    Z.map (Over.homMk (Spec.map (CommRingCat.ofHom f)) (Category.comp_id _) :
      D R f ⟶ Over.mk (𝟙 _)).op
  have ht (R : Type u) [CommRing R] (f : A₀ →+* R) (R' : Type u) [CommRing R']
      (f' : A₀ →+* R') (k : R →+* R') (hk : k.comp f = f') :
      t R' f' = t R f ≫ Z.map (affineTestMap f f' k hk).op := by
    rw [← Z.map_comp, ← op_comp]
    refine congrArg (fun q => Z.map (Quiver.Hom.op q)) (Over.OverMorphism.ext ?_)
    change Spec.map _ = (affineTestMap f f' k hk).left ≫ Spec.map _
    rw [affineTestMap_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hk]
  let v (R : Type u) [CommRing R] (f : A₀ →+* R) (i : Fin n) : L.E (Z.obj (op (D R f))) :=
    L.tr (t R f) (e i)
  have hv (R : Type u) [CommRing R] (f : A₀ →+* R) (R' : Type u) [CommRing R']
      (f' : A₀ →+* R') (k : R →+* R') (hk : k.comp f = f') (i : Fin n) :
      v R' f' i = L.tr (Z.map (affineTestMap f f' k hk).op) (v R f i) := by
    change L.tr (t R' f') (e i) = _
    rw [ht R f R' f' k hk, L.tr_comp]
  have hb (R : Type u) [CommRing R] (f : A₀ →+* R) := L.frame_basis _ _ (L.frame_tr (t R f) e he)
  let B (R : Type u) [CommRing R] (f : A₀ →+* R) := (hb R f).choose
  have hB (R : Type u) [CommRing R] (f : A₀ →+* R) (i : Fin n) : B R f i = v R f i :=
    (hb R f).choose_spec i
  let c (R : Type u) [CommRing R] (f : A₀ →+* R)
      (m : Z.obj (op (D R f)) ⟶ Z.obj (op (D R f))) (i j : Fin n) :
      Γ((Z.obj (op (D R f))).base.base.unop.left, ⊤) :=
    (B R f).repr (L.tr m (v R f i)) j
  have hc (R : Type u) [CommRing R] (f : A₀ →+* R)
      (m : Z.obj (op (D R f)) ⟶ Z.obj (op (D R f))) (i : Fin n) :
      L.tr m (v R f i) = ∑ j, c R f m i j • v R f j := by
    refine ((B R f).sum_repr (L.tr m (v R f i))).symm.trans ?_
    exact Finset.sum_congr rfl fun j _ => congrArg (c R f m i j • ·) (hB R f j)
  have uniq (R : Type u) [CommRing R] (f : A₀ →+* R)
      (m : Z.obj (op (D R f)) ⟶ Z.obj (op (D R f))) (i : Fin n)
      (g : Fin n → Γ((Z.obj (op (D R f))).base.base.unop.left, ⊤))
      (h : L.tr m (v R f i) = ∑ j, g j • v R f j) (j : Fin n) : c R f m i j = g j := by
    have h' : L.tr m (v R f i) = ∑ j, g j • B R f j :=
      h.trans (Finset.sum_congr rfl fun j _ => congrArg (g j • ·) (hB R f j).symm)
    change (B R f).repr (L.tr m (v R f i)) j = g j
    rw [h', (B R f).repr_sum_self]
  refine ⟨{ mat := fun R _ f m => Matrix.of fun i j => ρ R f (c R f m i j), one := ?_, mul := ?_,
            nat := ?_, inj := ?_ }⟩
  · intro R _ f
    ext i j
    have h : c R f (𝟙 _) i j = (1 : Matrix (Fin n) (Fin n) _) i j := by
      refine uniq R f _ i (fun j => (1 : Matrix (Fin n) (Fin n) _) i j) ?_ j
      rw [L.tr_id]
      simp [Matrix.one_apply]
    rw [Matrix.of_apply, h, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  · intro R _ f m m' _ hm'
    ext i k
    have h : c R f (m ≫ m') i k = ∑ j, c R f m i j * c R f m' j k := by
      refine uniq R f _ i (fun k => ∑ j, c R f m i j * c R f m' j k) ?_ k
      rw [L.tr_comp, hc R f m i, map_sum]
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [L.tr_smul_vertical m' hm', hc R f m' j, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _
    rw [Matrix.of_apply, h, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => map_mul _ _ _
  · intro R _ f R' _ f' k hk m m' _ _ hmm
    ext i j
    have h : c R' f' m' i j =
        (Z.map (affineTestMap f f' k hk).op).base.base.unop.left.appTop.hom (c R f m i j) := by
      refine uniq R' f' _ i (fun j =>
        (Z.map (affineTestMap f f' k hk).op).base.base.unop.left.appTop.hom (c R f m i j)) ?_ j
      rw [hv R f R' f' k hk i, ← L.tr_comp, ← hmm, L.tr_comp, hc R f m i, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [L.tr_smul, hv R f R' f' k hk j]
    rw [Matrix.of_apply, h, Matrix.map_apply, Matrix.of_apply]
    exact ρnat R f R' f' k hk _
  · intro R _ f m m' hm hmm h
    refine L.rigid _ (v R f) (L.frame_tr (t R f) e he) m m' hm hmm fun i => ?_
    rw [hc R f m i, hc R f m' i]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • v R f j) ?_
    exact (ρ R f).injective (congrFun (congrFun h i) j)

end LoopSections

end HodgeAtoms
