module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_matrices
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.comul
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_family
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_ring
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_section
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.loop_setup
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_diagram
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_forward
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_backward

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj Obj

universe u

namespace HodgeAtoms

/-- Morphisms of schemes agree when they agree on all affine test schemes. -/
theorem schemeHom_ext_of_affine {X Y : Scheme.{u}} (f g : X ⟶ Y)
    (h : ∀ (R : Type u) [CommRing R] (j : Spec (CommRingCat.of R) ⟶ X), j ≫ f = j ≫ g) :
    f = g :=
  X.affineCover.hom_ext _ _ fun i => h _ (X.affineCover.f i)

/-- Suppose that the loops of an object over an affine scheme have a faithful matrix
representation. If the object becomes a homotopy fixed object over a jointly injective family of
algebras, then it is a homotopy fixed object. -/
theorem torusFixed_descend {K : Type u} [Field K] {T : Grp (Over (Spec (CommRingCat.of K)))}
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (i : TorusReparametrizations T) {A₀ : Type u} [CommRing A₀]
    (b : Spec (CommRingCat.of A₀) ⟶ Spec (CommRingCat.of K)) (x : X.val.obj ⟨op (Over.mk b)⟩)
    (hρ : ∀ Z : (Over (Spec (CommRingCat.of A₀)))ᵒᵖ ⥤ A.action.Grothendieck,
      (∀ D : Over (Spec (CommRingCat.of A₀)), Z.obj (op D) =
        (actionFiberInclusion A ((Over.map b).obj D)).obj
          ((X.val.map (Over.homMk D.hom rfl :
            (Over.map b).obj D ⟶ Over.mk b).op.toLoc).toFunctor.obj x)) →
      Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
        (Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor →
      ∃ n, Nonempty (LoopMatrices A Z n))
    {κ : Type u} (B : κ → Type u) [∀ k, CommRing (B k)] (f : ∀ k, A₀ →+* B k)
    (hf : ∀ a, (∀ k, f k a = 0) → a = 0)
    (hx : ∀ k, (HomotopyFixedFiber.evaluateToFiber i.overTarget A
        (Over.mk (Spec.map (CommRingCat.ofHom (f k)) ≫ b))).essImage
      ((X.val.map (Over.homMk (Spec.map (CommRingCat.ofHom (f k))) :
        Over.mk (Spec.map (CommRingCat.ofHom (f k)) ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj x)) :
    (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk b)).essImage x := by
  obtain ⟨I, hι, hc, pts, pts_nat, hcomm⟩ := torusReparametrization_affineSetup i b
  obtain ⟨Z, label, hbase, hZobj, hlabel, hvert, hnat_lbl, hone_lbl, hmul_lbl⟩ :=
    torusFixedStage_loopModel_diagram X A i b x (torusSpec A₀ I) hc pts pts_nat
  obtain ⟨n, ⟨ρ⟩⟩ := hρ Z hZobj hbase
  obtain ⟨C, hC, s, g, hs, hu, inj, Θ, hΘ, key⟩ :=
    exists_loopRing X A hDM hSep b Z label hbase hvert hnat_lbl ρ
  have sect (k : κ) : ∃ φ : C →+* MonoidAlgebra (B k) (Multiplicative (I →₀ ℤ)),
      φ.comp s = MonoidAlgebra.mapRingHom _ (f k) ∧ IsTorusMatrix (g.map φ) := by
    obtain ⟨m, m1, mmul, mnat⟩ := torusFixedStage_loopModel_forward X A i b x (torusSpec A₀ I)
      pts pts_nat hcomm Z hZobj hbase label hlabel (Spec.map (CommRingCat.ofHom (f k))) (hx k)
    have hv : Spec.map (CommRingCat.ofHom (algebraMap (B k)
        (MonoidAlgebra (B k) (Multiplicative (I →₀ ℤ))))) ≫ Spec.map (CommRingCat.ofHom (f k)) =
        (Over.mk (Spec.map (CommRingCat.ofHom ((algebraMap (B k)
          (MonoidAlgebra (B k) (Multiplicative (I →₀ ℤ)))).comp (f k))))).hom := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    have h : (MonoidAlgebra.mapRingHom (Multiplicative (I →₀ ℤ)) (f k)).comp
        (algebraMap A₀ (MonoidAlgebra A₀ (Multiplicative (I →₀ ℤ)))) =
        (algebraMap (B k) (MonoidAlgebra (B k) (Multiplicative (I →₀ ℤ)))).comp (f k) :=
      RingHom.ext fun r => MonoidAlgebra.mapRingHom_single _ _ _
    have hm := loopFamily_isTorusMatrix Z label hvert ρ (f k) m m1 mmul mnat hv h
    let l := Θ _ _ (m _ _ hv (torusPoint _ (MonoidAlgebra.mapRingHom _ (f k)) h))
    let φ := (Spec.preimage l.val).hom
    have hφ : l.val = Spec.map (CommRingCat.ofHom φ) := (Spec.map_preimage l.val).symm
    refine ⟨φ, ?_, ?_⟩
    · have h2 := l.property
      rw [hφ, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at h2
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective (h2.trans (torusPoint_left _ _ h)))
    · rw [← key _ _ _ _ φ hφ]
      exact hm
  choose φ hφ hm using sect
  obtain ⟨ψ, hψ, hψm⟩ := torusLoops_descend s hs hu g inj B f hf φ hφ hm
  have hψs : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom s) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
    exact Spec.map_id _
  let l (D : Over (Spec (CommRingCat.of A₀))) (a : D ⟶ (torusSpec A₀ I).X) :
      {l : D.left ⟶ Spec (CommRingCat.of C) // l ≫ Spec.map (CommRingCat.ofHom s) = a.left} :=
    ⟨a.left ≫ Spec.map (CommRingCat.ofHom ψ), by
      exact (Category.assoc _ _ _).trans
        ((congrArg (a.left ≫ ·) hψs).trans (Category.comp_id _))⟩
  let m (D : Over (Spec (CommRingCat.of A₀))) (a : D ⟶ (torusSpec A₀ I).X) :=
    (Θ D a).symm (l D a)
  have hΘm (D a) : Θ D a (m D a) = l D a := (Θ D a).apply_symm_apply _
  have mnat {D E : Over (Spec (CommRingCat.of A₀))} (e : E ⟶ D) (a : D ⟶ (torusSpec A₀ I).X) :
      (m D a).val ≫ Z.map e.op = Z.map e.op ≫ (m E (e ≫ a)).val := by
    refine (hΘ e a _ rfl _ _).mp ?_
    rw [hΘm, hΘm]
    exact (Category.assoc _ _ _).symm
  refine torusFixedStage_loopModel_backward X A i b x (torusSpec A₀ I) pts pts_nat hcomm Z hZobj
    hbase label hlabel hone_lbl m (fun D a c => ?_) mnat
  let m' : {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D (a * c)} :=
    ⟨(m D a).val ≫ (m D c).val, by
      rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, (m D a).property,
        (m D c).property, hmul_lbl]⟩
  suffices h : m D (a * c) = m' from congrArg Subtype.val h
  apply (Θ D (a * c)).injective
  apply Subtype.ext
  refine schemeHom_ext_of_affine _ _ fun R _ j => ?_
  let q : A₀ →+* R := (Spec.preimage (j ≫ D.hom)).hom
  have hq : Spec.map (CommRingCat.ofHom q) = j ≫ D.hom := Spec.map_preimage _
  let E : Over (Spec (CommRingCat.of A₀)) := Over.mk (Spec.map (CommRingCat.ofHom q))
  let e : E ⟶ D := Over.homMk j hq.symm
  obtain ⟨χ₁, h₁, e₁⟩ := exists_torusPoint q (e ≫ a)
  obtain ⟨χ₂, h₂, e₂⟩ := exists_torusPoint q (e ≫ c)
  obtain ⟨χ₃, h₃, e₃⟩ := exists_torusPoint q (e ≫ (a * c))
  have hac : e ≫ (a * c) = (e ≫ a) * (e ≫ c) := MonObj.comp_mul e a c
  have hχ : ∀ w, χ₃ (MonoidAlgebra.single w 1) =
      χ₁ (MonoidAlgebra.single w 1) * χ₂ (MonoidAlgebra.single w 1) :=
    (torusPoint_mul_iff q χ₁ χ₂ χ₃ h₁ h₂ h₃).mp (by rw [← e₁, ← e₂, ← e₃, hac])
  have vert {D a} (m : {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D a}) :
      m.val.base.base = 𝟙 _ := by rw [m.property]; exact hvert D a
  have mat (d : E ⟶ (torusSpec A₀ I).X) (χ h) (hd : d = torusPoint q χ h) :
      ρ.mat R q (m E d).val = (g.map ψ).map χ := by
    refine (key R q d (m E d) (χ.comp ψ) ?_).trans rfl
    rw [hΘm, hd]
    exact (congrArg (· ≫ Spec.map (CommRingCat.ofHom ψ)) (torusPoint_left q χ h)).trans
      (Spec.map_comp _ _).symm
  let n' : {m : Z.obj (op E) ⟶ Z.obj (op E) // m.base = label E (e ≫ (a * c))} :=
    ⟨(m E (e ≫ a)).val ≫ (m E (e ≫ c)).val, by
      rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, (m E _).property,
        (m E _).property, hac, hmul_lbl]⟩
  have hn : m E (e ≫ (a * c)) = n' := by
    refine Subtype.ext (ρ.inj R q _ _ (vert _) ((m E _).property.trans n'.property.symm) ?_)
    refine (mat _ χ₃ h₃ e₃).trans (Eq.trans ?_ (ρ.mul R q _ _ (vert _) (vert _)).symm)
    rw [mat _ χ₁ h₁ e₁, mat _ χ₂ h₂ e₂]
    exact hψm.map_mul q χ₁ χ₂ χ₃ (RingHom.congr_fun h₁) (RingHom.congr_fun h₂)
      (RingHom.congr_fun h₃) hχ
  have hl := (hΘ e (a * c) _ rfl (m D (a * c)) (m E (e ≫ (a * c)))).mpr (mnat e _)
  have hr := (hΘ e (a * c) _ rfl m' n').mpr (by
    change ((m D a).val ≫ (m D c).val) ≫ Z.map e.op =
      Z.map e.op ≫ (m E (e ≫ a)).val ≫ (m E (e ≫ c)).val
    rw [Category.assoc, mnat, ← Category.assoc, mnat, Category.assoc])
  rw [hn] at hl
  exact hl.trans hr.symm

end HodgeAtoms
