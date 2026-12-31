module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.set_comparison.point_of_equations
import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseSheafification
import Mathlib.Tactic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite MvPolynomial

universe w v u

variable {D : Type w} [SmallCategory.{w} D] (K : GrothendieckTopology D)

/-- Substituting `1` for every variable commutes with renaming the variables. -/
theorem aeval_one_rename {X Y : Type w} (f : X → Y) (P : MvPolynomial X ℤ) :
    aeval (fun _ : Y => (1 : MvPolynomial Y ℤ)) (rename f P) =
      rename f (aeval (fun _ : X => (1 : MvPolynomial X ℤ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp]; simp

/-- Restriction in the free ring sheaf on `H` sends the variable of a section to the variable of its
restriction. -/
theorem toSheafify_free_map (H : Dᵒᵖ ⥤ Type w) {B B' : Dᵒᵖ} (f : B ⟶ B')
    (P : MvPolynomial (H.obj B) ℤ) :
    ((sheafify K (H ⋙ CommRingCat.free)).map f).hom
        (((toSheafify K (H ⋙ CommRingCat.free)).app B).hom P) =
      ((toSheafify K (H ⋙ CommRingCat.free)).app B').hom (rename (H.map f) P) :=
  (congrArg (fun k => k.hom P) ((toSheafify K (H ⋙ CommRingCat.free)).naturality f)).symm

/-- The sheafified map of a map of presheaves of rings, on sections coming from the presheaf. -/
theorem presheafToSheaf_map_toSheafify {Q Q' : Dᵒᵖ ⥤ CommRingCat.{w}} (b : Q ⟶ Q') (B : Dᵒᵖ)
    (x : Q.obj B) :
    (((presheafToSheaf K CommRingCat.{w}).map b).hom.app B).hom
        (((toSheafify K Q).app B).hom x) =
      ((toSheafify K Q').app B).hom ((b.app B).hom x) :=
  (congrArg (fun k => (k.app B).hom x) (toSheafify_naturality K b)).symm

/-- Two sections of a sheaf of sets with the same variable in its free ring sheaf are equal. -/
theorem eq_of_toSheafify_free_X_eq (H : Dᵒᵖ ⥤ Type w) (hH : Presieve.IsSheaf K H) {V : D}
    {h h' : H.obj (op V)}
    (e : ((toSheafify K (H ⋙ CommRingCat.free)).app (op V)).hom (MvPolynomial.X h) =
      ((toSheafify K (H ⋙ CommRingCat.free)).app (op V)).hom (MvPolynomial.X h')) : h = h' := by
  have := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijective_commRingCat.{w, w, w} K
  exact eq_of_free_variable_eq (K := ℤ) K H hH.isSeparated (sheafify K (H ⋙ CommRingCat.free))
    (fun B => ((toSheafify K (H ⋙ CommRingCat.free)).app (op B)).hom)
    (fun B P Q hPQ => ⟨Presheaf.equalizerSieve (F := H ⋙ CommRingCat.free) (X := op B) P Q, Presheaf.equalizerSieve_mem K (toSheafify K (H ⋙ CommRingCat.free))
      (X := op B) P Q hPQ, fun Z g hg => hg⟩) e

/-- A ring endomorphism of the sections over `V` of all sheaves of rings, natural in the sheaf,
sends variables in the free ring sheaf of a sheaf of sets to variables. -/
theorem exists_variable_image (H : Dᵒᵖ ⥤ Type w) (hH : Presieve.IsSheaf K H) (V : D)
    (θ : ∀ T : Sheaf K CommRingCat.{w}, T.obj.obj (op V) →+* T.obj.obj (op V))
    (hθ : ∀ {T T' : Sheaf K CommRingCat.{w}} (φ : T ⟶ T') (x : T.obj.obj (op V)),
      θ T' ((φ.hom.app (op V)).hom x) = (φ.hom.app (op V)).hom (θ T x))
    (g : H.obj (op V)) :
    ∃ h : H.obj (op V),
      ((toSheafify K (H ⋙ CommRingCat.free)).app (op V)).hom (MvPolynomial.X h) =
        θ ((presheafToSheaf K CommRingCat.{w}).obj (H ⋙ CommRingCat.free))
          (((toSheafify K (H ⋙ CommRingCat.free)).app (op V)).hom (MvPolynomial.X g)) := by
  have := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijective_commRingCat.{w, w, w} K
  let H₂ : Dᵒᵖ ⥤ Type w :=
    { obj := fun B => H.obj B ⊕ H.obj B
      map := fun f => ↾(Sum.map (H.map f) (H.map f))
      map_id := fun B => by ext x; cases x <;> simp
      map_comp := fun f g => by ext x; cases x <;> simp }
  let Q := H ⋙ CommRingCat.free
  let Q₂ := H₂ ⋙ CommRingCat.free
  let L := presheafToSheaf K CommRingCat.{w}
  let a : Q ⟶ Q₂ :=
    { app := fun B => CommRingCat.ofHom ((aeval (fun h : H.obj B =>
        (MvPolynomial.X (Sum.inl h) + MvPolynomial.X (Sum.inr h) :
          MvPolynomial (H.obj B ⊕ H.obj B) ℤ)) : _ →ₐ[ℤ] _) : _ →+* _)
      naturality := fun B B' f => CommRingCat.hom_ext (RingHom.ext fun P =>
        aeval_add_rename (K := ℤ) (H.map f) P) }
  let m : Q ⟶ Q₂ :=
    { app := fun B => CommRingCat.ofHom ((aeval (fun h : H.obj B =>
        (MvPolynomial.X (Sum.inl h) * MvPolynomial.X (Sum.inr h) :
          MvPolynomial (H.obj B ⊕ H.obj B) ℤ)) : _ →ₐ[ℤ] _) : _ →+* _)
      naturality := fun B B' f => CommRingCat.hom_ext (RingHom.ext fun P =>
        aeval_mul_rename (K := ℤ) (H.map f) P) }
  let i₁ : Q ⟶ Q₂ :=
    { app := fun B => CommRingCat.ofHom ((rename (Sum.inl : H.obj B → H.obj B ⊕ H.obj B) :
        MvPolynomial _ ℤ →ₐ[ℤ] _) : _ →+* _)
      naturality := fun B B' f => CommRingCat.hom_ext (RingHom.ext fun P =>
        (rename_rename (H.map f) Sum.inl P).trans
          (rename_rename Sum.inl (Sum.map (H.map f) (H.map f)) P).symm) }
  let i₂ : Q ⟶ Q₂ :=
    { app := fun B => CommRingCat.ofHom ((rename (Sum.inr : H.obj B → H.obj B ⊕ H.obj B) :
        MvPolynomial _ ℤ →ₐ[ℤ] _) : _ →+* _)
      naturality := fun B B' f => CommRingCat.hom_ext (RingHom.ext fun P =>
        (rename_rename (H.map f) Sum.inr P).trans
          (rename_rename Sum.inr (Sum.map (H.map f) (H.map f)) P).symm) }
  let o : Q ⟶ Q :=
    { app := fun B => CommRingCat.ofHom ((aeval (fun _ : H.obj B =>
        (1 : MvPolynomial (H.obj B) ℤ)) : _ →ₐ[ℤ] _) : _ →+* _)
      naturality := fun B B' f => CommRingCat.hom_ext (RingHom.ext fun P =>
        aeval_one_rename (H.map f) P) }
  -- the image under a sheafified map, on the variable of `g`
  have key : ∀ {Q' : Dᵒᵖ ⥤ CommRingCat.{w}} (b : Q ⟶ Q'),
      (((L.map b).hom.app (op V)).hom (θ (L.obj Q)
        (((toSheafify K Q).app (op V)).hom (MvPolynomial.X g)))) =
      θ (L.obj Q') (((toSheafify K Q').app (op V)).hom ((b.app (op V)).hom (MvPolynomial.X g))) := by
    intro Q' b
    rw [← hθ (L.map b)]
    exact congrArg (θ (L.obj Q')) (presheafToSheaf_map_toSheafify K b (op V) _)
  have eva : (a.app (op V)).hom (MvPolynomial.X g) =
      (i₁.app (op V)).hom (MvPolynomial.X g) + (i₂.app (op V)).hom (MvPolynomial.X g) := by
    refine (aeval_X _ g).trans ?_
    exact congrArg₂ (· + ·) (rename_X _ g).symm (rename_X _ g).symm
  have evm : (m.app (op V)).hom (MvPolynomial.X g) =
      (i₁.app (op V)).hom (MvPolynomial.X g) * (i₂.app (op V)).hom (MvPolynomial.X g) := by
    refine (aeval_X _ g).trans ?_
    exact congrArg₂ (· * ·) (rename_X _ g).symm (rename_X _ g).symm
  have evo : (o.app (op V)).hom (MvPolynomial.X g) = 1 := aeval_X _ g
  refine exists_point_of_equations (K := ℤ) K H hH (L.obj Q).obj (L.obj Q₂).obj
    ((isSheaf_iff_isSheaf_of_type K _).1
      ((sheafCompose K (forget CommRingCat.{w})).obj (L.obj Q)).property).isSeparated
    (fun B => ((toSheafify K Q).app (op B)).hom)
    (fun Z B g P => toSheafify_free_map K H g.op P)
    (fun B => ((toSheafify K Q₂).app (op B)).hom)
    (fun B x => ⟨_, Presheaf.imageSieve_mem K (toSheafify K Q) (U := op B) x,
      fun Z g hg => hg⟩)
    (fun B P P' h => ⟨Presheaf.equalizerSieve (F := Q) (X := op B) P P',
      Presheaf.equalizerSieve_mem K (toSheafify K Q) (X := op B) P P' h,
      fun Z g hg => hg⟩)
    (fun B P P' h => ⟨Presheaf.equalizerSieve (F := Q₂) (X := op B) P P',
      Presheaf.equalizerSieve_mem K (toSheafify K Q₂) (X := op B) P P' h,
      fun Z g hg => hg⟩)
    (L.map a).hom (L.map m).hom (L.map i₁).hom (L.map i₂).hom (L.map o).hom
    (fun B P => presheafToSheaf_map_toSheafify K a (op B) P)
    (fun B P => presheafToSheaf_map_toSheafify K m (op B) P)
    (fun B P => presheafToSheaf_map_toSheafify K i₁ (op B) P)
    (fun B P => presheafToSheaf_map_toSheafify K i₂ (op B) P)
    (fun B P => presheafToSheaf_map_toSheafify K o (op B) P) V _ ?_ ?_ ?_
  · rw [key a, key i₁, key i₂, eva, map_add, map_add]
  · rw [key m, key i₁, key i₂, evm, map_mul, map_mul]
  · rw [key o, evo, map_one, map_one]

end HodgeAtoms.Stack
