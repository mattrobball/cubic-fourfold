module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.descend_points
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Sites.Fpqc

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
open SeidelVarietyHelpers Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A covering family of functions of weight one supplies Zariski local sections
of the torus torsor by normalizing on each basic open and descending. -/
theorem exists_sections_of_scaling {U B : Over S} [ModObj (T).X U] (π : U ⟶ B)
    [hπ : IsFppfGTorsor (G := (T).X) π] [Smooth π.left] [Smooth B.hom]
    [IsSeparated U.hom] {I : Type} (x : I → Γ(U.left, ⊤))
    (hx : ∀ p : U.left, ∃ i, p ∈ U.left.basicOpen (x i))
    (hact : ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (u : 𝟙_ (Over S) ⟶ U) i,
      ptEval (g • u) (x i) = (torusPt _ g ⟨0⟩ : ℂ) * ptEval u (x i)) :
    ∃ (O : I → B.left.Opens) (s : ∀ i, Over.mk ((O i).ι ≫ B.hom) ⟶ U),
      (⨆ i, O i) = ⊤ ∧ ∀ i, s i ≫ π = Over.homMk (O i).ι rfl := by
  classical
  haveI : Smooth U.hom := by rw [← Over.w π]; infer_instance
  let D (i : I) := U.left.basicOpen (x i)
  let f (i : I) := (D i).ι ≫ π.left
  haveI hf (i : I) : Smooth (f i) := by unfold f; infer_instance
  let O (i : I) : B.left.Opens := ⟨Set.range (f i), (f i).isOpenMap.isOpen_range⟩
  have hcov : (⨆ i, O i) = ⊤ := by
    apply top_unique
    intro b _
    obtain ⟨p, rfl⟩ := hπ.isSurjective.surj b
    obtain ⟨i, hi⟩ := hx p
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ⟨p, hi⟩, rfl⟩
  have hs (i : I) : ∃ s : Over.mk ((O i).ι ≫ B.hom) ⟶ U,
      s ≫ π = Over.homMk (O i).ι rfl := by
    let A : Over S := Over.mk ((D i).ι ≫ U.hom)
    let Q : Over S := Over.mk ((O i).ι ≫ B.hom)
    let j : A ⟶ U := Over.homMk (D i).ι rfl
    let k : Q ⟶ B := Over.homMk (O i).ι rfl
    have hr : Set.range (f i) ⊆ Set.range (O i).ι := by
      rw [Scheme.Opens.range_ι]; exact Set.Subset.rfl
    let q : A ⟶ Q := Over.homMk (IsOpenImmersion.lift (O i).ι (f i) hr) (by
      change _ ≫ (O i).ι ≫ B.hom = (D i).ι ≫ U.hom
      rw [IsOpenImmersion.lift_fac_assoc]
      unfold f
      rw [Category.assoc, Over.w])
    have hq : q ≫ k = j ≫ π :=
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr)
    haveI : Smooth q.left :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsOpenImmersion.isPullback_lift_id (f i) (O i).ι hr).flip (hf i)
    haveI : Surjective q.left := by
      constructor
      intro b
      obtain ⟨a, ha⟩ := (show (O i).ι b ∈ Set.range (f i) from b.property)
      refine ⟨a, (O i).ι.isOpenEmbedding.injective ?_⟩
      change (q.left ≫ (O i).ι) a = _
      rw [show q.left ≫ (O i).ι = f i from IsOpenImmersion.lift_fac _ _ hr]
      exact ha
    haveI : Smooth Q.hom := by change Smooth ((O i).ι ≫ B.hom); infer_instance
    have hu : IsUnit (j.left.appTop (x i)) :=
      isUnit_appTop_of_mem j.left (x i) fun a => a.property
    let t := unitToTorus A (j.left.appTop (x i)) hu
    have ht (p : 𝟙_ (Over S) ⟶ A) :
        (torusPt _ (p ≫ t) ⟨0⟩ : ℂ) = ptEval (p ≫ j) (x i) := by
      rw [← a1Coord_jT, Category.assoc, unitToTorus_jT, a1Coord_comp, a1Fun_a1Of, ptEval_comp]
    let n : A ⟶ U := t⁻¹ • j
    have hn (p : 𝟙_ (Over S) ⟶ A) : p ≫ n = (p ≫ t)⁻¹ • (p ≫ j) := by
      simp only [n, Hom.smul_def, Hom.inv_def, Category.assoc, comp_lift_assoc]
    have hconst (p p' : 𝟙_ (Over S) ⟶ A) (he : p ≫ q = p' ≫ q) : p ≫ n = p' ≫ n := by
      obtain ⟨g, hg, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := (T).X) π
        (p ≫ j) (p' ≫ j) (by rw [Category.assoc, Category.assoc, ← hq,
          ← Category.assoc, he, Category.assoc])
      have heq : p' ≫ t = g * (p ≫ t) := by
        apply (torusPt (ULift.{0} (Fin 1))).injective
        funext l
        rw [Subsingleton.elim l ⟨0⟩, map_mul, Pi.mul_apply]
        apply Units.ext
        rw [Units.val_mul, ht, ht, ← hg, hact]
      rw [hn, hn, heq, ← hg, mul_inv_rev, mul_smul, inv_smul_smul]
    obtain ⟨s, hs, -⟩ := existsUnique_descend_of_points q n hconst
    refine ⟨s, ?_⟩
    have h : q ≫ s ≫ π = q ≫ k := by
      rw [← Category.assoc, hs, hq]
      unfold n
      rw [Hom.smul_def, Category.assoc, hπ.actOver, lift_snd_assoc]
    apply Over.OverMorphism.ext
    apply (cancel_epi q.left).mp
    exact congrArg Over.Hom.left h
  choose s hs' using hs
  exact ⟨O, s, hcov, hs'⟩

end HodgeAtoms
