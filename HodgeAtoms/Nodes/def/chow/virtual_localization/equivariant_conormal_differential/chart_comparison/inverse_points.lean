module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.inverse_image_section_locally_pulled_back
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_descent_tools

/-!
# Points of an inverse image and pulled-back functions

For a geometric morphism `g` and an object `W` of its source site, a point of `W` over `V` is a
section over `V` of the inverse image of the sheafified representable of `W`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite HodgeAtoms.Stack

namespace HodgeAtoms

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (g : GeometricMorphism J K)

local notation3 (prettyPrint := false) "aW " W:max =>
  CategoryTheory.Functor.obj (presheafToSheaf J (Type _))
    (CategoryTheory.Functor.obj yoneda W)
local notation3 (prettyPrint := false) "aM " k:max =>
  CategoryTheory.Functor.map (presheafToSheaf J (Type _))
    (CategoryTheory.Functor.map yoneda k)

/-- A property that holds locally on each member of a covering sieve holds locally. -/
theorem exists_covering_of_covering {E : Type*} [Category E] (L : GrothendieckTopology E) {V : E}
    {S : Sieve V} (hS : S ∈ L V) (Q : ∀ ⦃V' : E⦄, (V' ⟶ V) → Prop)
    (h : ∀ ⦃V₁ : E⦄ (v₁ : V₁ ⟶ V), S v₁ → ∃ R ∈ L V₁, ∀ ⦃V' : E⦄ (v : V' ⟶ V₁), R v →
      Q (v ≫ v₁)) :
    ∃ R ∈ L V, ∀ ⦃V' : E⦄ (v : V' ⟶ V), R v → Q v := by
  refine ⟨Sieve.bind S.arrows (fun _ v₁ hv₁ => (h v₁ hv₁).choose),
    L.bind_covering hS (fun _ _ hv => (h _ hv).choose_spec.1), ?_⟩
  rintro V' v ⟨V₁, v₂, v₁, hv₁, hv₂, rfl⟩
  exact (h v₁ hv₁).choose_spec.2 v₂ hv₂

/-- Pulling a function back along a point is applying the inverse image of the map of sheaves
represented by the function. -/
theorem pulledBackRingSections_eq_map (A : Sheaf J CommRingCat.{w}) {W : C} {V : D}
    (p : (g.L.obj (aW W)).obj.obj (op V)) (x : A.obj.obj (op W)) :
    cotangentPulledBackRingSections g (𝟙 ((ringedInverseImage g).obj A)) p x =
      (g.L.map (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W)
        ((sheafCompose J (forget CommRingCat.{w})).obj A)).symm
          (yonedaEquiv.symm x))).hom.app (op V) p := by
  rw [← evaluateDirectImageSection_ring]
  have h := RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget g A
    ((ringedInverseImage g).obj A) (𝟙 _)
  have h' := congrArg (fun m => m.hom.app (op W) x) h
  refine (congrArg (evaluateDirectImageSection g p) h').trans ?_
  refine (evaluateDirectImageSection_transpose g
    ((sheafCompose K (forget CommRingCat.{w})).map (𝟙 ((ringedInverseImage g).obj A))) p x).trans ?_
  rfl

/-- The map from the sheafified representable given by a function on a restricted object. -/
theorem sheafifiedSection_map {W W' : C} (k : W' ⟶ W) (F : Sheaf J (Type w))
    (x : F.obj.obj (op W)) :
    aM k ≫ ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W) F).symm
        (yonedaEquiv.symm x) =
      ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W') F).symm
        (yonedaEquiv.symm (F.obj.map k.op x)) := by
  refine ((sheafificationAdjunction J (Type w)).homEquiv_naturality_left_symm
    (yoneda.map k) (yonedaEquiv.symm x)).symm.trans ?_
  rw [yonedaEquiv_symm_naturality_left]
  rfl

/-- Restricting a pulled-back function is pulling back the restricted function along a point
lying over the restricted point. -/
theorem pulledBackRingSections_restrict (A : Sheaf J CommRingCat.{w}) {W W' : C} (k : W' ⟶ W)
    {V V' : D} (v : V' ⟶ V) (p : (g.L.obj (aW W)).obj.obj (op V))
    (p' : (g.L.obj (aW W')).obj.obj (op V'))
    (hp : (g.L.obj (aW W)).obj.map v.op p = (g.L.map (aM k)).hom.app (op V') p')
    (x : A.obj.obj (op W)) :
    ((ringedInverseImage g).obj A).obj.map v.op
        (cotangentPulledBackRingSections g (𝟙 _) p x) =
      cotangentPulledBackRingSections g (𝟙 _) p' (A.obj.map k.op x) := by
  rw [pulledBackRingSections_eq_map, pulledBackRingSections_eq_map]
  have e := sheafifiedSection_map k ((sheafCompose J (forget CommRingCat.{w})).obj A) x
  refine (NatTrans.naturality_apply (g.L.map (((sheafificationAdjunction J (Type w)).homEquiv
    (yoneda.obj W) ((sheafCompose J (forget CommRingCat.{w})).obj A)).symm
      (yonedaEquiv.symm x))).hom v.op p).symm.trans ?_
  rw [hp]
  refine Eq.trans ?_ (congrArg (fun m => (g.L.map m).hom.app (op V') p') e)
  rw [Functor.map_comp]
  rfl

/-- A point of a fibre product is a pair of points agreeing over the base. -/
theorem inversePoint_exists_of_isPullback {P W₁ W₂ Z : C} {fst : P ⟶ W₁} {snd : P ⟶ W₂}
    {f₁ : W₁ ⟶ Z} {f₂ : W₂ ⟶ Z} (h : IsPullback fst snd f₁ f₂) {V : D}
    (p₁ : (g.L.obj (aW W₁)).obj.obj (op V)) (p₂ : (g.L.obj (aW W₂)).obj.obj (op V))
    (hp : (g.L.map (aM f₁)).hom.app (op V) p₁ = (g.L.map (aM f₂)).hom.app (op V) p₂) :
    ∃ q : (g.L.obj (aW P)).obj.obj (op V),
      (g.L.map (aM fst)).hom.app (op V) q = p₁ ∧ (g.L.map (aM snd)).hom.app (op V) q = p₂ := by
  have : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  let G : C ⥤ Type w := yoneda ⋙ presheafToSheaf J (Type w) ⋙ g.L ⋙
    sheafToPresheaf K (Type w) ⋙ (evaluation Dᵒᵖ (Type w)).obj (op V)
  have : PreservesLimit (cospan f₁ f₂) G := inferInstance
  exact Types.exists_of_isPullback (h.map G) p₁ p₂ hp

/-- A point of a binary product is a pair of points. -/
theorem inversePoint_exists_of_isLimit_binaryFan {W₁ W₂ : C} (c : BinaryFan W₁ W₂)
    (hc : IsLimit c) {V : D} (p₁ : (g.L.obj (aW W₁)).obj.obj (op V))
    (p₂ : (g.L.obj (aW W₂)).obj.obj (op V)) :
    ∃ q : (g.L.obj (aW c.pt)).obj.obj (op V),
      (g.L.map (aM c.fst)).hom.app (op V) q = p₁ ∧
        (g.L.map (aM c.snd)).hom.app (op V) q = p₂ := by
  have : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  let G : C ⥤ Type w := yoneda ⋙ presheafToSheaf J (Type w) ⋙ g.L ⋙
    sheafToPresheaf K (Type w) ⋙ (evaluation Dᵒᵖ (Type w)).obj (op V)
  have : PreservesLimit (pair W₁ W₂) G := inferInstance
  have hc' : IsLimit (BinaryFan.mk c.fst c.snd) :=
    IsLimit.ofIsoLimit hc (BinaryFan.ext (Iso.refl _) (by simp) (by simp))
  have h := mapIsLimitOfPreservesOfIsLimit G c.fst c.snd hc'
  let s : BinaryFan (G.obj W₁) (G.obj W₂) :=
    BinaryFan.mk (P := PUnit.{w + 1}) (TypeCat.ofHom fun _ => p₁) (TypeCat.ofHom fun _ => p₂)
  obtain ⟨l, h₁, h₂⟩ := BinaryFan.IsLimit.lift' h s.fst s.snd
  exact ⟨l PUnit.unit, ConcreteCategory.congr_hom h₁ PUnit.unit,
    ConcreteCategory.congr_hom h₂ PUnit.unit⟩

/-- If two functions agree when pulled back along a point, then locally the point comes from an
object on which the two functions agree. -/
theorem inversePoint_locally_of_pulledBack_eq (A : Sheaf J CommRingCat.{w}) {W : C} {V : D}
    (p : (g.L.obj (aW W)).obj.obj (op V)) (x x' : A.obj.obj (op W))
    (h : cotangentPulledBackRingSections g (𝟙 ((ringedInverseImage g).obj A)) p x =
      cotangentPulledBackRingSections g (𝟙 ((ringedInverseImage g).obj A)) p x') :
    ∃ S ∈ K V, ∀ ⦃V' : D⦄ (v : V' ⟶ V), S v →
      ∃ (W' : C) (k : W' ⟶ W) (q : (g.L.obj (aW W')).obj.obj (op V')),
        (g.L.map (aM k)).hom.app (op V') q = (g.L.obj (aW W)).obj.map v.op p ∧
          A.obj.map k.op x = A.obj.map k.op x' := by
  have : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  rw [pulledBackRingSections_eq_map, pulledBackRingSections_eq_map] at h
  let F : Sheaf J (Type w) := (sheafCompose J (forget CommRingCat.{w})).obj A
  let sec (W' : C) (y : F.obj.obj (op W')) : aW W' ⟶ F :=
    ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W') F).symm (yonedaEquiv.symm y)
  have hsec : ∀ (W' : C) (y y' : F.obj.obj (op W')), sec W' y = sec W' y' → y = y' :=
    fun W' y y' e => yonedaEquiv.symm.injective
      (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W') F).symm.injective e)
  let f : aW W ⟶ F := sec W x
  let f' : aW W ⟶ F := sec W x'
  let E : Sheaf J (Type w) := equalizer f f'
  let ι : E ⟶ aW W := equalizer.ι f f'
  obtain ⟨y, hy⟩ : ∃ y : (g.L.obj E).obj.obj (op V), (g.L.map ι).hom.app (op V) y = p := by
    let G : Sheaf J (Type w) ⥤ Type w :=
      g.L ⋙ sheafToPresheaf K (Type w) ⋙ (evaluation Dᵒᵖ (Type w)).obj (op V)
    have : PreservesLimit (parallelPair f f') G := inferInstance
    have hlim := isLimitForkMapOfIsLimit G (equalizer.condition f f') (equalizerIsEqualizer f f')
    exact ((Types.type_equalizer_iff_unique _ _).1 ⟨hlim⟩ p h).exists
  let S : Sieve V :=
    { arrows := fun V' v =>
        ∃ (W' : C) (k : W' ⟶ W) (q : (g.L.obj (aW W')).obj.obj (op V')),
          (g.L.map (aM k)).hom.app (op V') q = (g.L.obj (aW W)).obj.map v.op p ∧
            A.obj.map k.op x = A.obj.map k.op x'
      downward_closed := by
        rintro V₁ V₂ v ⟨W', k, q, hq, hx⟩ u
        refine ⟨W', k, (g.L.obj (aW W')).obj.map u.op q, ?_, hx⟩
        refine (NatTrans.naturality_apply (g.L.map (aM k)).hom u.op q).trans ?_
        rw [hq, op_comp, Functor.map_comp]
        rfl }
  refine ⟨S, ?_, fun V' v hv => hv⟩
  refine K.transitive (inverseImage_section_locally_pulledBack g E V y) S ?_
  rintro V' v ⟨W₁, a, s, hs⟩
  let sh : aW W₁ ⟶ E :=
    ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W₁) E).symm (yonedaEquiv.symm s)
  have hs' : (g.L.obj E).obj.map v.op y = (g.L.map sh).hom.app (op V') a := by
    refine hs.trans ?_
    have e : (g.adj.unit.app E).hom.app (op W₁) s =
        ((g.adj.homEquiv E (g.L.obj E)) (𝟙 _)).hom.app (op W₁) s := by
      rw [Adjunction.homEquiv_id]
    rw [e, evaluateDirectImageSection_transpose, Category.comp_id]
  let m : aW W₁ ⟶ aW W := sh ≫ ι
  have hm : (g.L.map m).hom.app (op V') a = (g.L.obj (aW W)).obj.map v.op p := by
    have e₁ : (g.L.map m).hom.app (op V') a =
        (g.L.map ι).hom.app (op V') ((g.L.map sh).hom.app (op V') a) := by
      dsimp only [m]
      rw [Functor.map_comp]
      rfl
    rw [e₁, ← hs']
    refine (NatTrans.naturality_apply (g.L.map ι).hom v.op y).trans ?_
    rw [hy]
  let μ : (aW W).obj.obj (op W₁) :=
    ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W₁) (aW W) m).app (op W₁) (𝟙 W₁)
  have hμ : (sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W₁) (aW W) m =
      yonedaEquiv.symm μ := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have hcover := Presheaf.imageSieve_mem J (toSheafify J (yoneda.obj W)) μ
  obtain ⟨R, hR, hlift⟩ := inverseImage_representable_locally_lifts g hcover a
  refine K.superset_covering ?_ hR
  intro V'' u hu
  obtain ⟨W₂, k₁, ⟨k, hk⟩, q, hq⟩ := hlift u hu
  have hmk : aM k₁ ≫ m = aM k := by
    apply ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W₂) (aW W)).injective
    rw [(sheafificationAdjunction J (Type w)).homEquiv_naturality_left, hμ,
      yonedaEquiv_symm_naturality_left]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    refine hk.symm.trans ?_
    have e : (sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj W₂) (aW W) (aM k) =
        yoneda.map k ≫ toSheafify J (yoneda.obj W) := by
      rw [Adjunction.homEquiv_apply]
      exact ((sheafificationAdjunction J (Type w)).unit.naturality (yoneda.map k)).symm
    rw [e]
    change _ = (toSheafify J (yoneda.obj W)).app (op W₂) (𝟙 W₂ ≫ k)
    rw [Category.id_comp]
  refine ⟨W₂, k, q, ?_, ?_⟩
  · have e₁ : (g.L.map (aM k)).hom.app (op V'') q =
        (g.L.map m).hom.app (op V'') ((g.L.map (aM k₁)).hom.app (op V'') q) := by
      rw [← hmk, Functor.map_comp]
      rfl
    rw [e₁, hq]
    refine (NatTrans.naturality_apply (g.L.map m).hom u.op a).trans ?_
    rw [hm, op_comp, Functor.map_comp]
    rfl
  · apply hsec W₂
    change sec W₂ (F.obj.map k.op x) = sec W₂ (F.obj.map k.op x')
    have e : ∀ z : F.obj.obj (op W), sec W₂ (F.obj.map k.op z) = aM k ≫ sec W z :=
      fun z => (sheafifiedSection_map k F z).symm
    rw [e, e, ← hmk]
    dsimp only [m]
    simp only [Category.assoc]
    exact congrArg (fun t => aM k₁ ≫ sh ≫ t) (equalizer.condition f f')

end HodgeAtoms
