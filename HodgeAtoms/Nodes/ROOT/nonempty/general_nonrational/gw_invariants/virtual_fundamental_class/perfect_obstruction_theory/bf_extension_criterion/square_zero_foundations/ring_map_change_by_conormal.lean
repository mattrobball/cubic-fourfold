module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonArrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.pointwise_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square

/-!
# Changing a ring map by a map out of the conormal sheaf

Let `φ : A ⟶ B` be a map of sheaves of rings with two sections `σ₁`, `σ₂` and let `S : g⁻¹ B ⟶ A'` be a ring map.
A map `q` from the pullback of the conormal sheaf of `φ` to a square-zero ideal of `A'` gives another ring
map, `b ↦ S b + q [σ₂ b - σ₁ b]`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- A ring map plus a derivation along it with products zero is a ring map. -/
private theorem exists_ringHom_add {R T : Type*} [CommRing R] [CommRing T] (s : R →+* T) (d : R → T)
    (hadd : ∀ x y, d (x + y) = d x + d y) (hmul : ∀ x y, d (x * y) = s x * d y + s y * d x)
    (hsq : ∀ x y, d x * d y = 0) : ∃ r : R →+* T, ∀ x, r x = s x + d x := by
  have h1 : d 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, map_one, one_mul] at h
    exact left_eq_add.mp h
  let f : R →* T :=
    { toFun := fun x => s x + d x
      map_one' := by rw [map_one, h1, add_zero]
      map_mul' := fun x y => by
        rw [map_mul, hmul]
        linear_combination -hsq x y }
  exact ⟨RingHom.mk' f fun x y => by
    change s (x + y) + d (x + y) = s x + d x + (s y + d y)
    rw [map_add, hadd]; ring, fun x => rfl⟩

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')

/-- The pullback of a section along a composite of ring maps. -/
private theorem pulledBackRingSections_lift (g : GeometricMorphism J K) (φ' : A' ⟶ B')
    (S : (ringedInverseImage g).obj B ⟶ A') (T : (ringedInverseImage g).obj B ⟶ B') (hS : S ≫ φ' = T)
    {V : C} {U : D} (p : (g.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (b : B.obj.obj (op V)) :
    φ'.hom.app (op U) (cotangentPulledBackRingSections g S p b) = cotangentPulledBackRingSections g T p b := by
  have hc : (ringedInverseImage g).map (𝟙 B) ≫ T = S ≫ φ' := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, hS]
  exact congrArg (fun r => r b) (cotangentPulledBackRingSections_square g (𝟙 B) φ' S T hc p)

/-- The pullback of a section at a restricted point is the restriction. -/
private theorem pulledBackRingSections_restrict_point (g : GeometricMorphism J K)
    (S : (ringedInverseImage g).obj B ⟶ A') {V : C} {U U' : D} (f : U' ⟶ U)
    (p : (g.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (b : B.obj.obj (op V)) :
    cotangentPulledBackRingSections g S
        ((g.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.map f.op p) b =
      A'.obj.map f.op (cotangentPulledBackRingSections g S p b) :=
  (evaluateDirectImageSection_ring g S _ b).symm.trans
    ((evaluateDirectImageSection_point_map g ((sheafCompose K (forget CommRingCat.{u + 1})).obj A') f p _).trans
      (congrArg (A'.obj.map f.op) (evaluateDirectImageSection_ring g S p b)))

/-- The pullback of a restricted section is the pullback at the image of the point. -/
private theorem pulledBackRingSections_restrict_section (g : GeometricMorphism J K)
    (S : (ringedInverseImage g).obj B ⟶ A') {V V' : C} (v : V' ⟶ V) {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V'))).obj.obj (op U))
    (b : B.obj.obj (op V)) :
    cotangentPulledBackRingSections g S p (B.obj.map v.op b) =
      cotangentPulledBackRingSections g S
        ((g.L.map ((presheafToSheaf J (Type (u + 1))).map (yoneda.map v))).hom.app (op U) p) b := by
  refine (evaluateDirectImageSection_ring g S p _).symm.trans (Eq.trans ?_
    ((evaluateDirectImageSection_section_map g ((sheafCompose K (forget CommRingCat.{u + 1})).obj A') v p _).trans
      (evaluateDirectImageSection_ring g S _ b)))
  exact congrArg (evaluateDirectImageSection
    (F := (sheafCompose K (forget CommRingCat.{u + 1})).obj A') g p)
    (NatTrans.naturality_apply
      ((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ S).hom v.op b)

set_option hygiene false in
set_option quotPrecheck false in
/-- The conormal class of a section of the kernel. -/
local notation "Cls" => Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ

/-- The class of `σ₂ b - σ₁ b` is additive in `b`. -/
private theorem differenceClass_add [Sheaf.IsLocallySurjective φ] (σ₁ σ₂ : B ⟶ A) {V : C} (b c : B.obj.obj (op V))
    (h : ∀ b : B.obj.obj (op V), σ₂.hom.app (op V) b - σ₁.hom.app (op V) b ∈
      Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)) :
    Cls (op V) ⟨_, h (b + c)⟩ = Cls (op V) ⟨_, h b⟩ + Cls (op V) ⟨_, h c⟩ := by
  refine (congrArg (Cls (op V)) (Subtype.ext ?_)).trans
    (Stacks.Sites.Conormal.conormalClass_add.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V) ⟨_, h b⟩ ⟨_, h c⟩)
  change σ₂.hom.app (op V) (b + c) - σ₁.hom.app (op V) (b + c) =
    (σ₂.hom.app (op V) b - σ₁.hom.app (op V) b) + (σ₂.hom.app (op V) c - σ₁.hom.app (op V) c)
  rw [map_add, map_add]; ring

/-- The class of `σ₂ b - σ₁ b` is a derivation in `b`. -/
private theorem differenceClass_mul [Sheaf.IsLocallySurjective φ] (σ₁ σ₂ : B ⟶ A) (hσ₁ : σ₁ ≫ φ = 𝟙 B) (hσ₂ : σ₂ ≫ φ = 𝟙 B)
    {V : C} (b c : B.obj.obj (op V))
    (h : ∀ b : B.obj.obj (op V), σ₂.hom.app (op V) b - σ₁.hom.app (op V) b ∈
      Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)) :
    Cls (op V) ⟨_, h (b * c)⟩ = b • Cls (op V) ⟨_, h c⟩ + c • Cls (op V) ⟨_, h b⟩ := by
  have e₁ : φ.hom.app (op V) (σ₁.hom.app (op V) c) = c :=
    congrArg (fun f : B ⟶ B => f.hom.app (op V) c) hσ₁
  have e₂ : φ.hom.app (op V) (σ₂.hom.app (op V) b) = b :=
    congrArg (fun f : B ⟶ B => f.hom.app (op V) b) hσ₂
  have s₁ := Stacks.Sites.Conormal.conormalClass_smul.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V)
    (σ₂.hom.app (op V) b) ⟨_, h c⟩
  have s₂ := Stacks.Sites.Conormal.conormalClass_smul.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V)
    (σ₁.hom.app (op V) c) ⟨_, h b⟩
  refine (congrArg (Cls (op V)) (Subtype.ext ?_)).trans
    ((Stacks.Sites.Conormal.conormalClass_add.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ (op V)
      (σ₂.hom.app (op V) b • (⟨_, h c⟩ : Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)))
      (σ₁.hom.app (op V) c • (⟨_, h b⟩ : Stacks.Sites.Conormal.kernelIdeal φ.hom (op V)))).trans
      (congrArg₂ (· + ·) (s₁.trans (congrArg (· • Cls (op V) ⟨_, h c⟩) e₂))
        (s₂.trans (congrArg (· • Cls (op V) ⟨_, h b⟩) e₁))))
  change σ₂.hom.app (op V) (b * c) - σ₁.hom.app (op V) (b * c) =
    σ₂.hom.app (op V) b * (σ₂.hom.app (op V) c - σ₁.hom.app (op V) c) +
      σ₁.hom.app (op V) c * (σ₂.hom.app (op V) b - σ₁.hom.app (op V) b)
  rw [map_mul, map_mul]; ring

/-- Let `S : g⁻¹ B ⟶ A'` lift the structure map of `g`, let `m` be an `A'`-linear map from a `B'`-module `N` to
`A'` with products of values zero and values in the kernel of `φ'`, and let `q` be a map from the pullback of
the conormal sheaf of `φ` to `N`. Then `b ↦ S b + m (q [σ₂ b - σ₁ b])` is a ring map lifting the structure map. -/
@[blueprint "ring_map_change_by_conormal"]
theorem exists_ringMap_add_conormal [Sheaf.IsLocallySurjective φ] (σ₁ σ₂ : B ⟶ A) (hσ₁ : σ₁ ≫ φ = 𝟙 B) (hσ₂ : σ₂ ≫ φ = 𝟙 B)
    (h : ∀ (V : C) (b : B.obj.obj (op V)), σ₂.hom.app (op V) b - σ₁.hom.app (op V) b ∈
      Stacks.Sites.Conormal.kernelIdeal φ.hom (op V))
    (S : (ringedInverseImage g.geometric).obj B ⟶ A') (hS : S ≫ φ' = g.structureMap)
    (N : SheafOfModules.{u + 1} (ringCatSheaf B'))
    (m : ∀ U : D, N.val.obj (op U) → A'.obj.obj (op U))
    (madd : ∀ (U : D) (x y : N.val.obj (op U)), m U (x + y) = m U x + m U y)
    (msmul : ∀ (U : D) (a : A'.obj.obj (op U)) (x : N.val.obj (op U)),
      m U ((show (ringCatSheaf B').obj.obj (op U) from φ'.hom.app (op U) a) • x) = a * m U x)
    (mmap : ∀ (U U' : D) (f : U' ⟶ U) (x : N.val.obj (op U)),
      m U' (N.val.map f.op x) = A'.obj.map f.op (m U x))
    (mker : ∀ (U : D) (x : N.val.obj (op U)), φ'.hom.app (op U) (m U x) = 0)
    (msq : ∀ (U : D) (x y : N.val.obj (op U)), m U x * m U y = 0)
    (q : (modulePullback B B' g).obj
      (Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} J A B φ) ⟶ N) :
    ∃ S' : (ringedInverseImage g.geometric).obj B ⟶ A', S' ≫ φ' = g.structureMap ∧
      ∀ (V : C) (U : D) (p : (g.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U)) (b : B.obj.obj (op V)),
        cotangentPulledBackRingSections g.geometric S' p b =
          cotangentPulledBackRingSections g.geometric S p b +
            m U ((q.val.app (op U)).hom (modulePullbackPointValue g _ p (Cls (op V) ⟨_, h V b⟩))) := by
  have hSg : ∀ {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U)) (b : B.obj.obj (op V)),
      φ'.hom.app (op U) (cotangentPulledBackRingSections g.geometric S p b) =
        cotangentPulledBackRingSections g.geometric g.structureMap p b := fun p b =>
    pulledBackRingSections_lift g.geometric φ' S g.structureMap hS p b
  have hr : ∀ (V : C) (U : D) (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U)),
      ∃ r : B.obj.obj (op V) →+* A'.obj.obj (op U), ∀ b, r b =
        cotangentPulledBackRingSections g.geometric S p b +
          m U ((q.val.app (op U)).hom (modulePullbackPointValue g _ p (Cls (op V) ⟨_, h V b⟩))) := by
    intro V U p
    have hsm : ∀ (b : B.obj.obj (op V))
        (z : (Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} J A B φ).val.obj (op V)),
        m U ((q.val.app (op U)).hom (modulePullbackPointValue g _ p (b • z))) =
          cotangentPulledBackRingSections g.geometric S p b *
            m U ((q.val.app (op U)).hom (modulePullbackPointValue g _ p z)) := fun b z =>
      (congrArg (fun w => m U ((q.val.app (op U)).hom w))
        ((modulePullbackPointValue_linear g _ p).2 b z)).trans
        ((congrArg (m U) (map_smul (q.val.app (op U)).hom _ _)).trans
          ((congrArg (fun a => m U ((show (ringCatSheaf B').obj.obj (op U) from a) •
            (q.val.app (op U)).hom (modulePullbackPointValue g _ p z))) (hSg p b).symm).trans
            (msmul U _ _)))
    have had : ∀ z z' : (Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} J A B φ).val.obj (op V),
        m U ((q.val.app (op U)).hom (modulePullbackPointValue g _ p (z + z'))) =
          m U ((q.val.app (op U)).hom (modulePullbackPointValue g _ p z)) +
            m U ((q.val.app (op U)).hom (modulePullbackPointValue g _ p z')) := fun z z' =>
      (congrArg (fun w => m U ((q.val.app (op U)).hom w))
        ((modulePullbackPointValue_linear g _ p).1 z z')).trans
        ((congrArg (m U) (map_add (q.val.app (op U)).hom _ _)).trans (madd U _ _))
    refine exists_ringHom_add (cotangentPulledBackRingSections g.geometric S p) _ (fun b c => ?_)
      (fun b c => ?_) (fun b c => msq U _ _)
    · exact (congrArg (fun z => m U ((q.val.app (op U)).hom (modulePullbackPointValue g _ p z)))
        (differenceClass_add φ σ₁ σ₂ b c (h V))).trans (had _ _)
    · exact (congrArg (fun z => m U ((q.val.app (op U)).hom (modulePullbackPointValue g _ p z)))
        (differenceClass_mul φ σ₁ σ₂ hσ₁ hσ₂ b c (h V))).trans
        ((had _ _).trans (congrArg₂ (· + ·) (hsm b _) (hsm c _)))
  choose r hr using hr
  have hU : ∀ (V : C) (U U' : D) (f : U' ⟶ U) (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U)) (x : B.obj.obj (op V)),
      r V U' ((g.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.map f.op p) x =
        A'.obj.map f.op (r V U p x) := by
    intro V U U' f p x
    refine (hr V U' _ x).trans (Eq.trans ?_ (congrArg (A'.obj.map f.op) (hr V U p x)).symm)
    refine Eq.trans ?_ (map_add (A'.obj.map f.op).hom _ _).symm
    refine congrArg₂ (· + ·) (pulledBackRingSections_restrict_point g.geometric S f p x) ?_
    refine Eq.trans (congrArg (m U') ?_) (mmap U U' f _)
    exact (congrArg (q.val.app (op U')).hom (modulePullbackPointValue_restrict g _ f p _)).trans
      (PresheafOfModules.naturality_apply q.val f.op _)
  have hV : ∀ (V V' : C) (v : V' ⟶ V) (U : D) (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V'))).obj.obj (op U)) (x : B.obj.obj (op V)),
      r V' U p (B.obj.map v.op x) =
        r V U ((g.geometric.L.map ((presheafToSheaf J (Type (u + 1))).map (yoneda.map v))).hom.app (op U) p) x := by
    intro V V' v U p x
    refine (hr V' U p _).trans (Eq.trans ?_ (hr V U _ x).symm)
    refine congrArg₂ (· + ·) (pulledBackRingSections_restrict_section g.geometric S v p x) ?_
    refine congrArg (fun w => m U ((q.val.app (op U)).hom w)) ?_
    refine Eq.trans (congrArg (modulePullbackPointValue g _ p) ?_) (modulePullbackPointValue_map g _ v p _)
    refine Stacks.Sites.Conormal.conormalClass_map.{u + 1, u + 1, u + 1, u + 1} J A A B (𝟙 A) φ v.op _ _ ?_
    refine Eq.trans (congrArg₂ (· - ·) (NatTrans.naturality_apply σ₂.hom v.op x)
      (NatTrans.naturality_apply σ₁.hom v.op x)) ?_
    exact (map_sub (A.obj.map v.op).hom _ _).symm
  obtain ⟨S', hS'⟩ := exists_ringedInverseImage_hom_of_sections g.geometric r hU hV
  refine ⟨S', ringedInverseImage_hom_ext_sections g.geometric fun V U p b => ?_,
    fun V U p b => (hS' V U p b).trans (hr V U p b)⟩
  refine (pulledBackRingSections_lift g.geometric φ' S' _ rfl p b).symm.trans ?_
  refine (congrArg (φ'.hom.app (op U)) ((hS' V U p b).trans (hr V U p b))).trans ?_
  refine (map_add (φ'.hom.app (op U)).hom _ _).trans ?_
  exact (congrArg₂ (· + ·) (hSg p b) (mker U _)).trans (add_zero _)

end HodgeAtoms.Stack
