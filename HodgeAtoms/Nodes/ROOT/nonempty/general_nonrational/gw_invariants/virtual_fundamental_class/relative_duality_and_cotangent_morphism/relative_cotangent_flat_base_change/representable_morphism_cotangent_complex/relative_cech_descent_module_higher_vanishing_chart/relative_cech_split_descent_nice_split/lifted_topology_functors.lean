module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Sites.Precoverage

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {𝒮 : Type u₁} {A : Type u₂} {B : Type u₃} [Category.{v₁} 𝒮] [Category.{v₂} A]
  [Category.{v₃} B]

/-- The arrow `φ` of `A` is a cartesian lift, up to an isomorphism of the source, of the arrow `t`
of the base. -/
def IsCartesianLiftOf (s : A ⥤ 𝒮) {a' a : A} (φ : a' ⟶ a) {V : 𝒮} (t : V ⟶ s.obj a) : Prop :=
  s.IsStronglyCartesian (s.map φ) φ ∧ ∃ e : s.obj a' ≅ V, e.hom ≫ t = s.map φ

/-- A topology on a category over `𝒮` whose covering sieves are those which contain cartesian
lifts of all members of a covering family of the base. -/
def IsLiftedTopology (s : A ⥤ 𝒮) (κ : Precoverage 𝒮) (J : GrothendieckTopology A) : Prop :=
  ∀ (a : A) (S : Sieve a), S ∈ J a ↔ ∃ R ∈ κ (s.obj a), ∀ ⦃V : 𝒮⦄ (t : V ⟶ s.obj a), R t →
    ∃ (a' : A) (φ : a' ⟶ a), S φ ∧ IsCartesianLiftOf s φ t

theorem isCartesianLiftOf_iff (s : A ⥤ 𝒮) {a' a : A} (φ : a' ⟶ a) {V : 𝒮} (t : V ⟶ s.obj a) :
    IsCartesianLiftOf s φ t ↔
      s.IsStronglyCartesian (s.map φ) φ ∧ ∃ e : s.obj a' ≅ V, e.hom ≫ t = s.map φ := Iff.rfl

theorem isLiftedTopology_iff (s : A ⥤ 𝒮) (κ : Precoverage 𝒮) (J : GrothendieckTopology A) :
    IsLiftedTopology s κ J ↔ ∀ (a : A) (S : Sieve a), S ∈ J a ↔ ∃ R ∈ κ (s.obj a),
      ∀ ⦃V : 𝒮⦄ (t : V ⟶ s.obj a), R t →
        ∃ (a' : A) (φ : a' ⟶ a), S φ ∧ IsCartesianLiftOf s φ t := Iff.rfl

theorem existsUnique_of_isStronglyCartesian (s : A ⥤ 𝒮) {a' a b : A} (φ : a' ⟶ a)
    (hφ : s.IsStronglyCartesian (s.map φ) φ) (g : b ⟶ a) (h : s.obj b ⟶ s.obj a')
    (w : h ≫ s.map φ = s.map g) : ∃! k : b ⟶ a', k ≫ φ = g ∧ s.map k = h := by
  have : s.IsHomLift (h ≫ s.map φ) g := by rw [w]; infer_instance
  obtain ⟨k, ⟨hk₁, hk₂⟩, hu⟩ := hφ.universal_property' h g
  refine ⟨k, ⟨hk₂, (IsHomLift.eq_of_isHomLift s h k).symm⟩, ?_⟩
  rintro k' ⟨h₁, rfl⟩
  exact hu k' ⟨inferInstance, h₁⟩

variable (F : A ⥤ B) (s : B ⥤ 𝒮) (κ : Precoverage 𝒮) (E : MorphismProperty 𝒮)
  (JA : GrothendieckTopology A) (JB : GrothendieckTopology B)

/-- A functor over `𝒮` lifts coverings when the topologies are lifted from the base and arrows of
the base of the class `E` have cartesian lifts to the source. -/
theorem isCocontinuous_of_isLiftedTopology (hκ : ∀ ⦃V : 𝒮⦄ (R : Presieve V), R ∈ κ V →
      ∀ ⦃V'⦄ (t : V' ⟶ V), R t → E t)
    (hA : IsLiftedTopology (F ⋙ s) κ JA) (hB : IsLiftedTopology s κ JB)
    (hl : ∀ (a : A) ⦃V : 𝒮⦄ (t : V ⟶ s.obj (F.obj a)), E t →
      ∃ (a' : A) (φ : a' ⟶ a), IsCartesianLiftOf (F ⋙ s) φ t) :
    F.IsCocontinuous JA JB where
  cover_lift {a S} hS := by
    obtain ⟨R, hR, h⟩ := (hB _ _).1 hS
    refine (hA _ _).2 ⟨R, hR, fun V t ht => ?_⟩
    obtain ⟨b, φ, hSφ, hφ, e, he⟩ := h t ht
    obtain ⟨a', ψ, hψ, e', he'⟩ := hl a t (hκ R hR t ht)
    refine ⟨a', ψ, ?_, hψ, e', he'⟩
    obtain ⟨k, ⟨hk, -⟩, -⟩ := existsUnique_of_isStronglyCartesian s φ hφ (F.map ψ)
      (e'.hom ≫ e.inv) (by rw [Category.assoc, ← he, e.inv_hom_id_assoc]; exact he')
    change S (F.map ψ)
    rw [← hk]
    exact S.downward_closed hSφ k

/-- A functor over `𝒮` which preserves the cartesian lifts of arrows of the class `E` is
continuous for topologies lifted from the base. -/
theorem isContinuous_of_isLiftedTopology [E.IsStableUnderBaseChange] [E.RespectsIso]
    (hE : ∀ ⦃X Y Z : 𝒮⦄ (f : X ⟶ Z) (g : Y ⟶ Z), E f → HasPullback f g)
    (hκ : ∀ ⦃V : 𝒮⦄ (R : Presieve V), R ∈ κ V → ∀ ⦃V'⦄ (t : V' ⟶ V), R t → E t)
    (hA : IsLiftedTopology (F ⋙ s) κ JA) (hB : IsLiftedTopology s κ JB)
    (hl : ∀ (a : A) ⦃V : 𝒮⦄ (t : V ⟶ s.obj (F.obj a)), E t →
      ∃ (a' : A) (φ : a' ⟶ a), IsCartesianLiftOf (F ⋙ s) φ t)
    (hF : ∀ {a' a : A} (φ : a' ⟶ a), (F ⋙ s).IsStronglyCartesian ((F ⋙ s).map φ) φ →
      E (s.map (F.map φ)) → s.IsStronglyCartesian (s.map (F.map φ)) (F.map φ)) :
    F.IsContinuous JA JB where
  op_comp_isSheaf_of_types H := by
    intro a S hS
    let ι := { p : Σ a' : A, a' ⟶ a // S p.2 ∧
      (F ⋙ s).IsStronglyCartesian ((F ⋙ s).map p.2) p.2 ∧ E (s.map (F.map p.2)) }
    let X : ι → A := fun i => i.1.1
    let π : ∀ i : ι, X i ⟶ a := fun i => i.1.2
    obtain ⟨R, hR, hRS⟩ := (hA _ _).1 hS
    have hlift : ∀ ⦃V : 𝒮⦄ (t : V ⟶ s.obj (F.obj a)), R t → ∃ i : ι,
        IsCartesianLiftOf (F ⋙ s) (π i) t := by
      intro V t ht
      obtain ⟨a', φ, hS', hφ, e, he⟩ := hRS t ht
      refine ⟨⟨⟨a', φ⟩, hS', hφ, ?_⟩, hφ, e, he⟩
      change E ((F ⋙ s).map φ)
      rw [← he]
      exact (E.cancel_left_of_respectsIso e.hom t).2 (hκ R hR t ht)
    have hcovA : Sieve.ofArrows X π ∈ JA a := by
      refine (hA _ _).2 ⟨R, hR, fun V t ht => ?_⟩
      obtain ⟨i, hi⟩ := hlift t ht
      exact ⟨X i, π i, Sieve.ofArrows_mk X π i, hi⟩
    have hcovB : Sieve.ofArrows (fun i => F.obj (X i)) (fun i => F.map (π i)) ∈ JB (F.obj a) := by
      refine (hB _ _).2 ⟨R, hR, fun V t ht => ?_⟩
      obtain ⟨i, hi, e, he⟩ := hlift t ht
      exact ⟨F.obj (X i), F.map (π i), Sieve.ofArrows_mk _ _ i, hF _ hi i.2.2.2, e, he⟩
    have hT := (isSheaf_iff_isSheaf_of_type _ _).1 H.property
    have hH := (Presieve.isSheafFor_arrows_iff H.obj (fun i => F.map (π i))).1
      ((Presieve.isSheafFor_iff_generate _).2 (hT _ hcovB))
    have hsep : ∀ {c : A} (T : Sieve c), T ∈ JA c → ∀ y z : H.obj.obj (op (F.obj c)),
        (∀ ⦃d : A⦄ (g : d ⟶ c), T g → H.obj.map (F.map g).op y = H.obj.map (F.map g).op z) →
          y = z := by
      intro c T hTc y z hyz
      obtain ⟨R', hR', h'⟩ := (hA _ _).1 hTc
      have hcov : Sieve.functorPushforward F T ∈ JB (F.obj c) := by
        refine (hB _ _).2 ⟨R', hR', fun V t ht => ?_⟩
        obtain ⟨a', φ, hTφ, hφ, e, he⟩ := h' t ht
        have hEφ : E ((F ⋙ s).map φ) := by
          rw [← he]
          exact (E.cancel_left_of_respectsIso e.hom t).2 (hκ R' hR' t ht)
        exact ⟨F.obj a', F.map φ, ⟨a', φ, 𝟙 _, hTφ, (Category.id_comp _).symm⟩, hF φ hφ hEφ, e, he⟩
      refine (hT _ hcov).isSeparatedFor.ext ?_
      rintro d g ⟨a', φ, k, hφ, rfl⟩
      rw [op_comp, H.obj.map_comp]
      exact congrArg (H.obj.map k.op) (hyz φ hφ)
    intro x hx
    have hcomp : Presieve.Arrows.Compatible H.obj (fun i => F.map (π i))
        (fun i => x (π i) i.2.1) := by
      intro i j b gi gj hg
      change gi ≫ F.map (π i) = gj ≫ F.map (π j) at hg
      let ti : s.obj (F.obj (X i)) ⟶ s.obj (F.obj a) := s.map (F.map (π i))
      let tj : s.obj (F.obj (X j)) ⟶ s.obj (F.obj a) := s.map (F.map (π j))
      have : HasPullback tj ti := hE tj ti j.2.2.2
      have hpr : E (pullback.snd tj ti) := E.pullback_snd tj ti j.2.2.2
      obtain ⟨c, χ, hχ, e, he⟩ := hl (X i) (pullback.snd tj ti) hpr
      have he' : e.hom ≫ pullback.snd tj ti = s.map (F.map χ) := he
      have hEχ : E (s.map (F.map χ)) := by
        rw [← he']; exact (E.cancel_left_of_respectsIso e.hom _).2 hpr
      obtain ⟨χ', ⟨hχ', hsχ'⟩, -⟩ := existsUnique_of_isStronglyCartesian (F ⋙ s) (π j) j.2.2.1
        (χ ≫ π i) (e.hom ≫ pullback.fst tj ti) (by
          rw [Functor.map_comp, Category.assoc]
          refine (congrArg (e.hom ≫ ·) pullback.condition).trans ?_
          exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ti) he'))
      have hw : s.map gj ≫ tj = s.map gi ≫ ti := by
        rw [← s.map_comp, ← s.map_comp, hg]
      obtain ⟨k, ⟨hk, hsk⟩, -⟩ := existsUnique_of_isStronglyCartesian s (F.map χ) (hF χ hχ hEχ)
        gi (pullback.lift (s.map gj) (s.map gi) hw ≫ e.inv) (by
          rw [Category.assoc, ← he', e.inv_hom_id_assoc, pullback.lift_snd])
      have hk' : k ≫ F.map χ' = gj := by
        refine (existsUnique_of_isStronglyCartesian s (F.map (π j)) (hF _ j.2.2.1 j.2.2.2)
          (gj ≫ F.map (π j)) (s.map gj) (s.map_comp _ _).symm).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
        · rw [Category.assoc, ← F.map_comp, hχ', F.map_comp, ← Category.assoc, hk, hg]
        · rw [s.map_comp, hsk, Category.assoc]
          refine (congrArg (fun t => pullback.lift (s.map gj) (s.map gi) hw ≫ e.inv ≫ t)
            hsχ').trans ?_
          rw [e.inv_hom_id_assoc, pullback.lift_fst]
      have h1 := hx χ χ' i.2.1 j.2.1 hχ'.symm
      rw [← hk, ← hk', op_comp, op_comp, H.obj.map_comp, H.obj.map_comp]
      exact congrArg (H.obj.map k.op) h1
    obtain ⟨t, ht, -⟩ := hH _ hcomp
    have hfinal : ∀ ⦃c : A⦄ (ψ : c ⟶ a) (hψ : S ψ),
        H.obj.map (F.map ψ).op t = x ψ hψ := by
      intro c ψ hψ
      refine hsep _ (JA.pullback_stable ψ hcovA) _ _ ?_
      rintro d g ⟨c', k, _, ⟨i⟩, hk⟩
      have h1 : H.obj.map (F.map g).op (H.obj.map (F.map ψ).op t) =
          H.obj.map (F.map k).op (H.obj.map (F.map (π i)).op t) := by
        have : F.map g ≫ F.map ψ = F.map k ≫ F.map (π i) := by
          rw [← F.map_comp, ← F.map_comp, hk]
        have h2 := congrArg (fun m => H.obj.map m.op t) this
        rw [op_comp, op_comp, H.obj.map_comp, H.obj.map_comp] at h2
        exact h2
      refine h1.trans ?_
      refine (congrArg (H.obj.map (F.map k).op) (ht i)).trans ?_
      exact hx k g i.2.1 hψ hk
    refine ⟨t, hfinal, ?_⟩
    · intro t' ht'
      refine hsep S hS _ _ ?_
      intro d g hg
      exact (ht' g hg).trans (hfinal g hg).symm

end HodgeAtoms
