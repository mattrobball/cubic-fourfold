module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.space_rep_extract
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Sites.Pretopology
import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {I : Type} [Small.{u} I] {A : I → Scheme.{u}} {X : SchPseudofunctor.{u}}
  {q : ∀ i, (schemeStack (A i)).toSchPseudofunctor.StrongTrans X}
  {qσ : (schemeStack (∐ A)).toSchPseudofunctor.StrongTrans X}
  {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans X}
  {R : SpaceRep qσ t} {Ri : ∀ i, SpaceRep (q i) t}

/-- Descent for maps out of the coproduct representing space: a family of maps out of the
summand representing spaces to an algebraic space `Z` descends along the legs `l i` (each leg
whose image under the representing equivalence of `R` is the pullback triple built from `α`
and the summand equivalence) to a map out of the coproduct representing space. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep_space_rep_desc_exists"]
theorem coproduct_spaceRep_desc_exists
    (α : ∀ (i : I) (b : Scheme.{u}ᵒᵖ) (x : (yoneda.obj (A i)).obj b),
      ((q i).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (qσ.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (x ≫ Limits.Sigma.ι A i))))
    (l : ∀ i, (Ri i).space ⟶ R.space)
    (hl : ∀ (i : I) (b : Scheme.{u}ᵒᵖ) (z : (Ri i).space.obj b),
      Nonempty ((R.equiv b).obj (ULift.up (Discrete.mk ((l i).app b z))) ≅
        (⟨ULift.up (Discrete.mk
            ((pt (yoneda.obj (A i)) (T := b.unop)
              (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).fst) ≫ Limits.Sigma.ι A i)),
          ULift.up (Discrete.mk
            (pt (yoneda.obj T) (T := b.unop)
              (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).snd)),
          (α i b (pt (yoneda.obj (A i)) (T := b.unop)
            (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).fst)).symm ≪≫
            (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).iso⟩ :
          CategoricalPullback (qσ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))
    {Z : AlgSpace.{u}}
    (f : ∀ i, (⟨(Ri i).space, (Ri i).isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶ Z) :
    ∃ m : (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶ Z,
      ∀ i, (ObjectProperty.homMk (l i) :
        (⟨(Ri i).space, (Ri i).isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶
          (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})) ≫ m = f i := by
  classical
  have hZ : Presieve.IsSheaf Scheme.fppfTopology Z.obj :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology Z.obj).mp Z.property.isSheaf
  -- The first component of a restricted point is the restriction of the first component.
  have pt_map : ∀ {S : Scheme.{u}} {v : (schemeStack S).toSchPseudofunctor.StrongTrans X}
      (Srep : SpaceRep v t) {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (z : Srep.space.obj b),
      pt (yoneda.obj S) (((Srep.equiv b').obj
          (ULift.up (Discrete.mk (Srep.space.map u z)))).fst) =
        (yoneda.obj S).map u (pt (yoneda.obj S)
          (((Srep.equiv b).obj (ULift.up (Discrete.mk z))).fst)) := by
    intro S v Srep b b' u z
    exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S)
      (((Srep.naturality u).hom.app (ULift.up (Discrete.mk z))).fst)).trans
      (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj S) u.toLoc _)
  -- Sections of `Z` are separated over a covering sieve.
  have sep : ∀ {b : Scheme.{u}} {S : Sieve b} (hS : S ∈ Scheme.fppfTopology b)
      {x y : Z.obj.obj (op b)}
      (h : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ b), S f → Z.obj.map f.op x = Z.obj.map f.op y),
      x = y := by
    intro b S hS x y h
    exact (hZ S hS).isSeparatedFor.ext h
  -- Gluing a section of `Z` from locally existing, stable, unique candidates.
  have glue : ∀ {b : Scheme.{u}} {S : Sieve b} (hS : S ∈ Scheme.fppfTopology b)
      (Rel : ∀ ⦃Y : Scheme.{u}⦄, (Y ⟶ b) → Z.obj.obj (op Y) → Prop)
      (stable : ∀ ⦃Y W : Scheme.{u}⦄ (f : Y ⟶ b) (g : W ⟶ Y) (s : Z.obj.obj (op Y)),
        Rel f s → Rel (g ≫ f) (Z.obj.map g.op s))
      (unique : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ b) (s t₁ : Z.obj.obj (op Y)),
        Rel f s → Rel f t₁ → s = t₁)
      (local_exists : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ b), S f → ∃ s, Rel f s),
      ∃ t : Z.obj.obj (op b), ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ b), S f → Rel f (Z.obj.map f.op t) := by
    intro b S hS Rel stable unique local_exists
    have hF : Presieve.IsSheaf Scheme.fppfTopology Z.obj := hZ
    let x : Presieve.FamilyOfElements Z.obj S.arrows :=
      fun Y f hf => Classical.choose (local_exists f hf)
    have hx : x.Compatible := (Presieve.compatible_iff_sieveCompatible x).2 (by
      intro Y W f g hf
      apply unique (g ≫ f)
      · exact Classical.choose_spec (local_exists (g ≫ f) (S.downward_closed hf g))
      · exact stable f g (x f hf) (Classical.choose_spec (local_exists f hf)))
    obtain ⟨t, ht, _⟩ := hF S hS x hx
    refine ⟨t, ?_⟩
    intro Y f hf
    rw [ht f hf]
    exact Classical.choose_spec (local_exists f hf)
  -- Over the `i`-th pullback open, the first component factors through the `i`-th summand.
  have lft_exists : ∀ (b : Scheme.{u}ᵒᵖ) (z : R.space.obj b) (i : I),
      ∃ lft : (((pt (yoneda.obj (∐ A)) (((R.equiv b).obj
            (ULift.up (Discrete.mk z))).fst)) ⁻¹ᵁ
          (Limits.Sigma.ι A i).opensRange).toScheme) ⟶ A i,
        lft ≫ Limits.Sigma.ι A i =
          (((pt (yoneda.obj (∐ A)) (((R.equiv b).obj
            (ULift.up (Discrete.mk z))).fst)) ⁻¹ᵁ
          (Limits.Sigma.ι A i).opensRange).ι) ≫
            pt (yoneda.obj (∐ A)) (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) := by
    intro b z i
    exact ⟨IsOpenImmersion.lift _ _ (by rintro _ ⟨o, rfl⟩; exact o.property),
      IsOpenImmersion.lift_fac _ _ _⟩
  -- The pullback opens cover `b` in the fppf topology.
  have cover_mem : ∀ (b : Scheme.{u}ᵒᵖ) (z : R.space.obj b),
      Sieve.ofArrows
        (fun i => (((pt (yoneda.obj (∐ A)) (((R.equiv b).obj
            (ULift.up (Discrete.mk z))).fst)) ⁻¹ᵁ
          (Limits.Sigma.ι A i).opensRange).toScheme))
        (fun i => (((pt (yoneda.obj (∐ A)) (((R.equiv b).obj
            (ULift.up (Discrete.mk z))).fst)) ⁻¹ᵁ
          (Limits.Sigma.ι A i).opensRange).ι)) ∈ Scheme.fppfTopology b.unop := by
    intro b z
    set μ : b.unop ⟶ ∐ A :=
      pt (yoneda.obj (∐ A)) (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) with hμdef
    have hmem : Presieve.ofArrows
        (fun i => ((μ ⁻¹ᵁ (Limits.Sigma.ι A i).opensRange).toScheme))
        (fun i => ((μ ⁻¹ᵁ (Limits.Sigma.ι A i).opensRange).ι)) ∈
        Scheme.zariskiPrecoverage b.unop := by
      rw [Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨fun x => ?_, fun i => inferInstance⟩
      obtain ⟨i, w, hw⟩ :=
        ((Scheme.ofArrows_mem_precoverage_iff @IsOpenImmersion).1
          (sigmaOpenCover A).mem₀).1 (μ x)
      refine ⟨i, ⟨x, ?_⟩, ?_⟩
      · show μ x ∈ (Limits.Sigma.ι A i).opensRange
        rw [Scheme.Hom.mem_opensRange]
        refine ⟨w, ?_⟩
        simp only [sigmaOpenCover_f] at hw
        exact hw
      · rfl
    have hz : Sieve.ofArrows
        (fun i => ((μ ⁻¹ᵁ (Limits.Sigma.ι A i).opensRange).toScheme))
        (fun i => ((μ ⁻¹ᵁ (Limits.Sigma.ι A i).opensRange).ι)) ∈
        Scheme.zariskiTopology b.unop :=
      Precoverage.generate_mem_toGrothendieck hmem
    exact AlgebraicGeometry.Scheme.zariskiTopology_le_fppfTopology _ hz
  -- The descended value at a point of `R`, characterised after restriction along any
  -- factorisation of the first component through a summand.
  have key : ∀ (b : Scheme.{u}ᵒᵖ) (z : R.space.obj b),
      ∃ t : Z.obj.obj b, ∀ {Y : Scheme.{u}} (φ : Y ⟶ b.unop) (i : I) (qi : Y ⟶ A i),
        qi ≫ Limits.Sigma.ι A i =
            φ ≫ pt (yoneda.obj (∐ A)) (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) →
        ∀ zr : (Ri i).space.obj (op Y),
          (l i).app (op Y) zr = R.space.map φ.op z →
          pt (yoneda.obj (A i)) (((Ri i).equiv (op Y)).obj
            (ULift.up (Discrete.mk zr))).fst = qi →
          Z.obj.map φ.op t = (f i).hom.app (op Y) zr := by
    intro b z
    set μ : b.unop ⟶ ∐ A :=
      pt (yoneda.obj (∐ A)) (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) with hμdef
    have hlft := lft_exists b z
    choose lft hlftfac using hlft
    have hS := cover_mem b z
    have rel_unique : ∀ {Y : Scheme.{u}} (φ : Y ⟶ b.unop) {s t₁ : Z.obj.obj (op Y)},
        (∃ i, ∃ qi : Y ⟶ A i,
          qi ≫ Limits.Sigma.ι A i =
            φ ≫ pt (yoneda.obj (∐ A)) (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) ∧
          ∃ zr : (Ri i).space.obj (op Y),
            (l i).app (op Y) zr = R.space.map φ.op z ∧
            pt (yoneda.obj (A i)) (((Ri i).equiv (op Y)).obj
              (ULift.up (Discrete.mk zr))).fst = qi ∧
            s = (f i).hom.app (op Y) zr) →
        (∃ i, ∃ qi : Y ⟶ A i,
          qi ≫ Limits.Sigma.ι A i =
            φ ≫ pt (yoneda.obj (∐ A)) (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) ∧
          ∃ zr : (Ri i).space.obj (op Y),
            (l i).app (op Y) zr = R.space.map φ.op z ∧
            pt (yoneda.obj (A i)) (((Ri i).equiv (op Y)).obj
              (ULift.up (Discrete.mk zr))).fst = qi ∧
            t₁ = (f i).hom.app (op Y) zr) →
        s = t₁ := by
      intro Y φ s t₁ hs ht
      obtain ⟨i, qi, hqi, zrs, hlzrs, hpts, rfl⟩ := hs
      obtain ⟨j, qj, hqj, zrt, hlzrt, hptt, rfl⟩ := ht
      by_cases hij : i = j
      · subst hij
        have hqiqj : qi = qj :=
          (cancel_mono (Limits.Sigma.ι A i)).1 (hqi.trans hqj.symm)
        have hzY : pt (yoneda.obj (∐ A)) (((R.equiv (op Y)).obj
              (ULift.up (Discrete.mk (R.space.map φ.op z)))).fst) =
            qi ≫ Limits.Sigma.ι A i := by
          rw [pt_map R φ.op z]; exact hqi.symm
        obtain ⟨zr0, -, -, huniq0⟩ := coproduct_spaceRep_extract α l hl i
          (R.space.map φ.op z) qi hzY
        rw [huniq0 zrs hlzrs hpts, huniq0 zrt hlzrt (hptt.trans hqiqj.symm)]
      · have hempty : IsEmpty Y := by
          refine ⟨fun y => ?_⟩
          have happ : ∀ {i : I} {qi : Y ⟶ A i},
              qi ≫ Limits.Sigma.ι A i =
                φ ≫ pt (yoneda.obj (∐ A)) (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) →
              μ (φ y) = Limits.Sigma.ι A i (qi y) := by
            intro i qi hqi
            have h := congrArg (fun ψ : Y ⟶ ∐ A => ψ y) hqi
            simpa [Scheme.Hom.comp_apply] using h.symm
          have h1 : μ (φ y) ∈ (Limits.Sigma.ι A i).opensRange :=
            (Scheme.Hom.mem_opensRange).2 ⟨qi y, (happ hqi).symm⟩
          have h2 : μ (φ y) ∈ (Limits.Sigma.ι A j).opensRange :=
            (Scheme.Hom.mem_opensRange).2 ⟨qj y, (happ hqj).symm⟩
          have hd := AlgebraicGeometry.disjoint_opensRange_sigmaι A i j hij
          have hmem : μ (φ y) ∈
              ((Limits.Sigma.ι A i).opensRange ⊓ (Limits.Sigma.ι A j).opensRange) :=
            ⟨h1, h2⟩
          rw [hd.eq_bot] at hmem
          exact hmem
        haveI := hempty
        have hbot : (⊥ : Sieve Y) ∈ Scheme.fppfTopology Y :=
          AlgebraicGeometry.Scheme.zariskiTopology_le_fppfTopology _
            (Scheme.bot_mem_grothendieckTopology Y)
        exact (hZ (⊥ : Sieve Y) hbot).isSeparatedFor.ext (fun {W} {ψ} hf => False.elim hf)
    have stable : ∀ {Y W : Scheme.{u}} (φ : Y ⟶ b.unop) (g : W ⟶ Y) (s : Z.obj.obj (op Y)),
        (∃ i, ∃ qi : Y ⟶ A i,
          qi ≫ Limits.Sigma.ι A i =
            φ ≫ pt (yoneda.obj (∐ A)) (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) ∧
          ∃ zr : (Ri i).space.obj (op Y),
            (l i).app (op Y) zr = R.space.map φ.op z ∧
            pt (yoneda.obj (A i)) (((Ri i).equiv (op Y)).obj
              (ULift.up (Discrete.mk zr))).fst = qi ∧
            s = (f i).hom.app (op Y) zr) →
        (∃ i, ∃ qi : W ⟶ A i,
          qi ≫ Limits.Sigma.ι A i =
            (g ≫ φ) ≫ pt (yoneda.obj (∐ A)) (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) ∧
          ∃ zr : (Ri i).space.obj (op W),
            (l i).app (op W) zr = R.space.map (g ≫ φ).op z ∧
            pt (yoneda.obj (A i)) (((Ri i).equiv (op W)).obj
              (ULift.up (Discrete.mk zr))).fst = qi ∧
            Z.obj.map g.op s = (f i).hom.app (op W) zr) := by
      intro Y W φ g s hs
      obtain ⟨i, qi, hqi, zr, hlzr, hpt, rfl⟩ := hs
      refine ⟨i, g ≫ qi, by rw [Category.assoc, Category.assoc, hqi],
        (Ri i).space.map g.op zr, ?_, ?_, ?_⟩
      · rw [NatTrans.naturality_apply, hlzr]
        simp only [← types_comp_apply, ← Functor.map_comp, op_comp, Quiver.Hom.op_unop]
      · rw [pt_map (Ri i) g.op zr, hpt]
        exact rfl
      · exact (NatTrans.naturality_apply (f i).hom g.op zr).symm
    have local_exists : ∀ {Y : Scheme.{u}} (φ : Y ⟶ b.unop),
        Sieve.ofArrows
          (fun i => (((pt (yoneda.obj (∐ A)) (((R.equiv b).obj
              (ULift.up (Discrete.mk z))).fst)) ⁻¹ᵁ
            (Limits.Sigma.ι A i).opensRange).toScheme))
          (fun i => (((pt (yoneda.obj (∐ A)) (((R.equiv b).obj
              (ULift.up (Discrete.mk z))).fst)) ⁻¹ᵁ
            (Limits.Sigma.ι A i).opensRange).ι)) φ →
        ∃ s : Z.obj.obj (op Y), ∃ i, ∃ qi : Y ⟶ A i,
          qi ≫ Limits.Sigma.ι A i =
            φ ≫ pt (yoneda.obj (∐ A)) (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) ∧
          ∃ zr : (Ri i).space.obj (op Y),
            (l i).app (op Y) zr = R.space.map φ.op z ∧
            pt (yoneda.obj (A i)) (((Ri i).equiv (op Y)).obj
              (ULift.up (Discrete.mk zr))).fst = qi ∧
            s = (f i).hom.app (op Y) zr := by
      intro Y φ hφ
      obtain ⟨i, g, hg⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hφ
      have hfact : (g ≫ lft i) ≫ Limits.Sigma.ι A i =
          φ ≫ pt (yoneda.obj (∐ A)) (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) := by
        rw [Category.assoc, hlftfac i, ← Category.assoc, ← hg]
      have hzY : pt (yoneda.obj (∐ A)) (((R.equiv (op Y)).obj
            (ULift.up (Discrete.mk (R.space.map φ.op z)))).fst) =
          (g ≫ lft i) ≫ Limits.Sigma.ι A i := by
        rw [pt_map R φ.op z]; exact hfact.symm
      obtain ⟨zr, hlzr, hpt, -⟩ := coproduct_spaceRep_extract α l hl i
        (R.space.map φ.op z) (g ≫ lft i) hzY
      exact ⟨(f i).hom.app (op Y) zr, i, g ≫ lft i, hfact, zr, hlzr, hpt, rfl⟩
    obtain ⟨t, ht⟩ := glue hS
      (fun {Y} (φ : Y ⟶ b.unop) (s : Z.obj.obj (op Y)) => ∃ i, ∃ qi : Y ⟶ A i,
        qi ≫ Limits.Sigma.ι A i =
          φ ≫ pt (yoneda.obj (∐ A)) (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst) ∧
        ∃ zr : (Ri i).space.obj (op Y),
          (l i).app (op Y) zr = R.space.map φ.op z ∧
          pt (yoneda.obj (A i)) (((Ri i).equiv (op Y)).obj
            (ULift.up (Discrete.mk zr))).fst = qi ∧
          s = (f i).hom.app (op Y) zr)
      (fun {Y W} φ g s hs => stable φ g s hs)
      (fun {Y} φ s t₁ hs ht => rel_unique φ hs ht)
      (fun {Y} φ hφ => local_exists φ hφ)
    refine ⟨t, fun {Y} φ i qi hfact zr hlzr hpt => ?_⟩
    have hφS : Sieve.ofArrows
          (fun i => (((pt (yoneda.obj (∐ A)) (((R.equiv b).obj
              (ULift.up (Discrete.mk z))).fst)) ⁻¹ᵁ
            (Limits.Sigma.ι A i).opensRange).toScheme))
          (fun i => (((pt (yoneda.obj (∐ A)) (((R.equiv b).obj
              (ULift.up (Discrete.mk z))).fst)) ⁻¹ᵁ
            (Limits.Sigma.ι A i).opensRange).ι)) φ := by
      rw [Sieve.mem_ofArrows_iff]
      refine ⟨i, IsOpenImmersion.lift _ φ ?_, (IsOpenImmersion.lift_fac _ _ _).symm⟩
      rintro _ ⟨y, rfl⟩
      refine ⟨⟨φ y, ?_⟩, ?_⟩
      · show μ (φ y) ∈ (Limits.Sigma.ι A i).opensRange
        rw [Scheme.Hom.mem_opensRange]
        refine ⟨qi y, ?_⟩
        have h := congrArg (fun ψ : Y ⟶ ∐ A => ψ y) hfact
        simpa [Scheme.Hom.comp_apply] using h
      · rfl
    exact rel_unique φ (ht φ hφS) ⟨i, qi, hfact, zr, hlzr, hpt, rfl⟩
  choose t ht using key
  -- The descended values are natural in the test scheme.
  have hnat : ∀ {X Y : Scheme.{u}ᵒᵖ} (u : X ⟶ Y) (z : R.space.obj X),
      t Y (R.space.map u z) = Z.obj.map u (t X z) := by
    intro X Y u z
    apply sep (cover_mem Y (R.space.map u z))
    intro W φ hφ
    obtain ⟨i, g, hg⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hφ
    obtain ⟨lft, hlft⟩ := lft_exists Y (R.space.map u z) i
    have hμ' : pt (yoneda.obj (∐ A)) (((R.equiv Y).obj
          (ULift.up (Discrete.mk (R.space.map u z)))).fst) =
        u.unop ≫ pt (yoneda.obj (∐ A)) (((R.equiv X).obj (ULift.up (Discrete.mk z))).fst) := by
      rw [pt_map R u z]
      exact rfl
    have hfact' : (g ≫ lft) ≫ Limits.Sigma.ι A i =
        φ ≫ pt (yoneda.obj (∐ A)) (((R.equiv Y).obj
          (ULift.up (Discrete.mk (R.space.map u z)))).fst) := by
      rw [Category.assoc, hlft, ← Category.assoc, ← hg]
    have hfact : (g ≫ lft) ≫ Limits.Sigma.ι A i =
        (φ ≫ u.unop) ≫ pt (yoneda.obj (∐ A)) (((R.equiv X).obj (ULift.up (Discrete.mk z))).fst) := by
      rw [hfact', hμ', Category.assoc]
    have hz' : pt (yoneda.obj (∐ A)) (((R.equiv (op W)).obj
          (ULift.up (Discrete.mk (R.space.map φ.op (R.space.map u z))))).fst) =
        (g ≫ lft) ≫ Limits.Sigma.ι A i := by
      rw [pt_map R φ.op (R.space.map u z)]; exact hfact'.symm
    obtain ⟨zr, hlzr, hpt, -⟩ := coproduct_spaceRep_extract α l hl i
      (R.space.map φ.op (R.space.map u z)) (g ≫ lft) hz'
    have hlzr2 : (l i).app (op W) zr = R.space.map (φ ≫ u.unop).op z := by
      rw [hlzr]
      simp only [← types_comp_apply, ← Functor.map_comp, op_comp, Quiver.Hom.op_unop]
    have hh := ht X z (φ ≫ u.unop) i (g ≫ lft) hfact zr hlzr2 hpt
    rw [ht Y (R.space.map u z) φ i (g ≫ lft) hfact' zr hlzr hpt, ← hh]
    simp only [← types_comp_apply, ← Functor.map_comp, op_comp, Quiver.Hom.op_unop]
  refine ⟨ObjectProperty.homMk ?_, ?_⟩
  · refine { app := fun b => TypeCat.ofHom (t b), naturality := ?_ }
    intro X Y u
    ext z
    show t Y (R.space.map u z) = Z.obj.map u (t X z)
    exact hnat u z
  · intro i
    have key2 : ∀ η : R.space ⟶ Z.obj,
        (ObjectProperty.homMk (l i) :
          (⟨(Ri i).space, (Ri i).isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶
            (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})) ≫
          (ObjectProperty.homMk η :
            (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶ Z) =
          ObjectProperty.homMk ((l i) ≫ η) := by
      intro η
      rw [← ObjectProperty.homMk_eta ((ObjectProperty.homMk (l i) :
          (⟨(Ri i).space, (Ri i).isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶
            (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})) ≫
          (ObjectProperty.homMk η :
            (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶ Z))]
      congr 1
    rw [key2, ← ObjectProperty.homMk_eta (f i)]
    congr 1
    ext b zr
    show t b ((l i).app b zr) = (f i).hom.app b zr
    obtain ⟨e⟩ := hl i b zr
    have hμz : pt (yoneda.obj (∐ A)) (((R.equiv b).obj
          (ULift.up (Discrete.mk ((l i).app b zr)))).fst) =
        pt (yoneda.obj (A i)) (((Ri i).equiv b).obj (ULift.up (Discrete.mk zr))).fst ≫
          Limits.Sigma.ι A i :=
      hom_eq (yoneda.obj (∐ A)) e.hom.fst
    have hh := ht b ((l i).app b zr) (𝟙 b.unop) i
      (pt (yoneda.obj (A i)) (((Ri i).equiv b).obj (ULift.up (Discrete.mk zr))).fst)
      (by rw [Category.id_comp]; exact hμz.symm) zr (by simp) rfl
    simpa using hh

end HodgeAtoms.Stack
