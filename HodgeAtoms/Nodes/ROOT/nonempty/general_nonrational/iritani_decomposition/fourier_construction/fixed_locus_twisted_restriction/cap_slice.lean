module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_lines
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_family
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option quotPrecheck false
variable {S : Scheme.{0}} {H : Grp (Over S)} {X : FppfSliceStack S}
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "A" => (trivialCoherentAction (yonedaGrp.obj H) X.val).action
local notation "M" => Pseudofunctor.CoGrothendieck.map
local notation "C" => Stack.markedCurveTotalMap

/-- The affine split objects of the slice atlas are cover-dense on the absolute quotient. -/
theorem bigJFixed_cap_slice {Z : StackInGroupoids.{0}}
    (p : A ⟶ (π).comp ((D).comp Z.toSchPseudofunctor)) :
    let J := bigJFixed_label_atlas (X := X) (H := H) (Y := Z.toSchPseudofunctor) p
    (∀ x : Z.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : X.val.CoGrothendieck) (f : J.obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base) →
    let V := fun R : CommRingCat.{0} => Σ u : Spec R ⟶ S, X.val.obj ⟨op (Over.mk u)⟩
    let w := fun {R} (i : V R) => (⟨Over.mk i.1, i.2⟩ : X.val.CoGrothendieck)
    let I := fun (R : CommRingCat.{0}) (x : Z.toSchPseudofunctor.obj ⟨op (Spec R)⟩) =>
      {y : V R // (J.obj (w y)).fiber = x}
    let q₀ := fun i : Σ R, Σ x, I R x =>
      (⟨Spec i.1, i.2.1⟩ : Z.toSchPseudofunctor.CoGrothendieck)
    (inducedFunctor q₀).IsCoverDense
      ((Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology) := by
  intro J cover V w I q₀
  refine ⟨fun x => ?_⟩
  obtain ⟨y, f, hf, hp, hs⟩ := cover x
  let C₀ := y.base.left.affineCover
  let g (k : C₀.I₀) : Spec Γ(C₀.X k, ⊤) ⟶ y.base.left := (C₀.X k).isoSpec.inv ≫ C₀.f k
  let r (k : C₀.I₀) : Over.mk (g k ≫ y.base.hom) ⟶ y.base := Over.homMk (g k) rfl
  let z (k : C₀.I₀) : V Γ(C₀.X k, ⊤) := ⟨_, (X.val.map (r k).op.toLoc).toFunctor.obj y.fiber⟩
  let j (k : C₀.I₀) : Σ R, Σ x, I R x := ⟨_, _, z k, rfl⟩
  let q (k : C₀.I₀) : w (z k) ⟶ y := ⟨r k, 𝟙 _⟩
  let m (k : C₀.I₀) : q₀ (j k) ⟶ x := J.map (q k) ≫ f
  refine Functor.mem_restrictedTopology_of_functorPushforward_mem ?_
  have h : Presieve.ofArrows (fun k => Spec Γ(C₀.X k, ⊤)) (fun k => (m k).base) ∈
      Scheme.fppfPrecoverage x.base := by
    apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
    constructor
    · intro s
      obtain ⟨u, rfl⟩ := hs.surj s
      obtain ⟨k,v,hv⟩ := C₀.exists_eq u
      obtain ⟨w, hw⟩ := (C₀.X k).isoSpec.inv.surjective v
      refine ⟨k, w, ?_⟩
      change (((C₀.X k).isoSpec.inv ≫ C₀.f k) ≫ f.base) w = _
      exact congrArg (fun r => f.base r) ((congrArg (fun q => C₀.f k q) hw).trans hv)
    · intro k
      let r : y.base.left ⟶ x.base := f.base
      have : Flat r := hf
      have : LocallyOfFinitePresentation r := hp
      change Flat (((C₀.X k).isoSpec.inv ≫ C₀.f k) ≫ r) ∧ LocallyOfFinitePresentation (((C₀.X k).isoSpec.inv ≫ C₀.f k) ≫ r)
      constructor <;> infer_instance
  refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck h)
  erw [Sieve.generate_le_iff]
  rintro _ _ ⟨k⟩
  exact ⟨_, m k, 𝟙 _, Presieve.in_coverByImage (inducedFunctor q₀)
    (Y := (j k : InducedCategory _ q₀)) (m k), (Category.id_comp _).symm⟩

end HodgeAtoms
