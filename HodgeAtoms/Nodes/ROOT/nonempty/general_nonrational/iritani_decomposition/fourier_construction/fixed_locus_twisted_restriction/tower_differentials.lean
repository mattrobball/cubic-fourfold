module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_simplicial
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "ev(" A "," i ")" => (Under.post (X := A) ((evaluation _ _).obj i)).mapArrow
local notation "res(" B "," j "," α ")" =>
  (Under.post (X := B) ((evaluation _ _).obj j) ⋙ Under.map α).mapArrow


open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "aug(" B "," P ")" =>
  (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
    (PresheafCotangent.augmentedModule P)
local notation "gen(" B "," P "," V "," x ")" =>
  ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit.app
    (PresheafCotangent.augmentedModule P)).app (op V)
      (PresheafCotangent.generator P (op V) x)
local notation "dmap(" B "," f ")" =>
  (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).map
    (PresheafCotangent.augmentedModuleMap f)

/-- The compatible tower lifts induce a square of simplicial sheaf modules,
with both vertical maps evaluated on all differential generators. -/
theorem bigJFixed_tower_differentials {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} {B Q S : Sheaf K CommRingCat.{w}}
    (u : A ⟶ P) (v : P ⟶ R) (u' : B ⟶ Q) (v' : Q ⟶ S)
    (g : RingedToposMorphism R S)
    (a : (ringedInverseImage g.geometric).obj A ⟶ B)
    (b : (ringedInverseImage g.geometric).obj P ⟶ Q)
    (_ha : (ringedInverseImage g.geometric).map u ≫ b = a ≫ u')
    (hb : (ringedInverseImage g.geometric).map v ≫ g.structureMap = b ≫ v') :
    let E := fun V => (presheafToSheaf J (Type w)).obj (yoneda.obj V)
    let I := Σ V : C, Σ U : D, (g.geometric.L.obj (E V)).obj.obj (op U)
    let i := fun t : I => op t.1
    let j := fun t : I => op t.2.1
    let α := fun t : I => CommRingCat.ofHom (cotangentPulledBackRingSections g.geometric a t.2.2)
    let β := fun t : I => CommRingCat.ofHom (cotangentPulledBackRingSections g.geometric b t.2.2)
    let γ := fun t : I => CommRingCat.ofHom (cotangentPulledBackRingSections g.geometric g.structureMap t.2.2)
    let X := towerTarget u.hom v.hom
    let Y := towerTarget u'.hom v'.hom
    let W := towerStages u.hom v.hom
    let T := W ⋙ Over.forget X
    let W' := towerStages u'.hom v'.hom
    let T' := W' ⋙ Over.forget Y
    ∀ (r : ∀ t, T ⋙ ev(A.obj,i t) ⟶ T' ⋙ res(B.obj,j t,α t)),
      (∀ t n,
        ((W.obj n).hom.left.right.app (i t) ≫ β t =
          ((r t).app n).left.right ≫
            (W'.obj n).hom.left.right.app (j t)) ∧
        ((W.obj n).hom.right.right.app (i t) ≫ γ t =
          ((r t).app n).right.right ≫
            (W'.obj n).hom.right.right.app (j t))) →
      (∀ (t s : I) (c : s.1 ⟶ t.1) (d : s.2.1 ⟶ t.2.1),
        (g.geometric.L.obj (E t.1)).obj.map d.op t.2.2 =
          (g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map c))).hom.app (j s) s.2.2 →
        ∀ n, (T.obj n).left.right.map c.op ≫ ((r s).app n).left.right =
          ((r t).app n).left.right ≫ (T'.obj n).left.right.map d.op ∧
          (T.obj n).right.right.map c.op ≫ ((r s).app n).right.right =
          ((r t).app n).right.right ≫ (T'.obj n).right.right.map d.op) →

    let L := W ⋙ towerLeftAug u.hom v.hom
    let L' := W' ⋙ towerLeftAug u'.hom v'.hom
    let N := W ⋙ towerRightAug u.hom v.hom
    let N' := W' ⋙ towerRightAug u'.hom v'.hom
    let H :=
      PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
    let H' :=
      PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf S).obj)
    let F := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    ∃ (k : L ⋙ PresheafCotangent.augmentedDifferentials (u ≫ v).hom ⋙ H ⟶ L' ⋙ PresheafCotangent.augmentedDifferentials (u' ≫ v').hom ⋙ H' ⋙ moduleDirectImage g)
      (l : N ⋙ PresheafCotangent.augmentedDifferentials (u ≫ v).hom ⋙ H ⟶ N' ⋙ PresheafCotangent.augmentedDifferentials (u' ≫ v').hom ⋙ H' ⋙ moduleDirectImage g),
      (∀ n, dmap(R,(towerAugMap u.hom v.hom).app (W.obj n)) ≫ l.app n =
        k.app n ≫ (moduleDirectImage g).map
          dmap(S,(towerAugMap u'.hom v'.hom).app (W'.obj n))) ∧
      (∀ n (V : C) (U : D) (p : (g.geometric.L.obj (E V)).obj.obj (op U))
        (x : (L.obj n).left.right.obj (op V)),
        evaluateDirectImageSection (F := F.obj aug(S,L'.obj n)) g.geometric p
          ((k.app n).val.app (op V) (gen(R,L.obj n,V,x))) =
          gen(S,L'.obj n,U,((r ⟨V,U,p⟩).app n).left.right x)) ∧
      ∀ n (V : C) (U : D) (p : (g.geometric.L.obj (E V)).obj.obj (op U))
        (x : (N.obj n).left.right.obj (op V)),
        evaluateDirectImageSection (F := F.obj aug(S,N'.obj n)) g.geometric p
          ((l.app n).val.app (op V) (gen(R,N.obj n,V,x))) =
          gen(S,N'.obj n,U,((r ⟨V,U,p⟩).app n).right.right x) := by

  intro E I i j α β γ X Y W T W' T' r hr sq L L' N N' H H' F
  have nat (V : C) (U U' : D) (d : U' ⟶ U) (p : (g.geometric.L.obj (E V)).obj.obj (op U)) :=
    sq ⟨V,U,p⟩ ⟨V,U',(g.geometric.L.obj (E V)).obj.map d.op p⟩ (𝟙 V) d
      (by simp)
  have resq (V V' : C) (c : V' ⟶ V) (U : D) (p : (g.geometric.L.obj (E V')).obj.obj (op U)) :=
    sq ⟨V,U,(g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map c))).hom.app (op U) p⟩
      ⟨V',U,p⟩ c (𝟙 U) (by simp [j])
  let m1 (n : SimplexCategoryᵒᵖ) {V : C} {U : D}
      (p : (g.geometric.L.obj (E V)).obj.obj (op U)) :
      (L.obj n).left.right.obj (op V) →+* (L'.obj n).left.right.obj (op U) :=
    ((r ⟨V,U,p⟩).app n).left.right.hom
  obtain ⟨k,hk⟩ := bigJFixed_augmented_simplicial (u ≫ v) (u' ≫ v') g a L L' m1
    (by
      intro n V U U' d p x
      have e := (nat V U U' d p n).1
      rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp] at e
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x)
    (by
      intro n V V' c U p x
      have e := (resq V V' c U p n).1
      rw [op_id, CategoryTheory.Functor.map_id] at e
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x)
    (by
      intro n V U p x
      let t : I := ⟨V,U,p⟩

      have e : v.hom.app (i t) ≫ γ t = β t ≫ v'.hom.app (j t) :=
        CommRingCat.hom_ext (cotangentPulledBackRingSections_square g.geometric v v' b g.structureMap hb p).symm
      have q := congrArg (fun f => (W.obj n).hom.left.right.app (i t) ≫ f) e
      rw [← Category.assoc _ (β t), (hr t n).1, Category.assoc] at q
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom q.symm) x)
    (by
      intro n V U p x
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Under.w ((r ⟨V,U,p⟩).app n).left)) x)
    (by
      intro m n θ V U p x
      have e := congrArg (fun f => f.left.right) ((r ⟨V,U,p⟩).naturality θ)
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x)
  let m2 (n : SimplexCategoryᵒᵖ) {V : C} {U : D}
      (p : (g.geometric.L.obj (E V)).obj.obj (op U)) :
      (N.obj n).left.right.obj (op V) →+* (N'.obj n).left.right.obj (op U) :=
    ((r ⟨V,U,p⟩).app n).right.right.hom
  obtain ⟨l,hl⟩ := bigJFixed_augmented_simplicial (u ≫ v) (u' ≫ v') g a N N' m2
    (by
      intro n V U U' d p x
      have e := (nat V U U' d p n).2
      rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp] at e
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x)
    (by
      intro n V V' c U p x
      have e := (resq V V' c U p n).2
      rw [op_id, CategoryTheory.Functor.map_id] at e
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x)
    (by
      intro n V U p x
      let t : I := ⟨V,U,p⟩
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hr t n).2.symm) x)
    (by
      intro n V U p x
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Under.w ((r ⟨V,U,p⟩).app n).right)) x)
    (by
      intro m n θ V U p x
      have e := congrArg (fun f => f.right.right) ((r ⟨V,U,p⟩).naturality θ)
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x)

  refine ⟨k,l,?_,hk,hl⟩
  intro n
  refine bigJFixed_augmented_square (u ≫ v) (u' ≫ v') g
    ((towerAugMap u.hom v.hom).app (W.obj n))
    ((towerAugMap u'.hom v'.hom).app (W'.obj n)) (k.app n) (l.app n)
    (fun V U p x => m1 n p x) (hk n) ?_
  intro V U p x
  have e := congrArg (fun f => f.right) ((r ⟨V,U,p⟩).app n).w
  have q : m2 n p ((W.obj n).left.hom.right.app (op V) x) =
      (W'.obj n).left.hom.right.app (op U) (m1 n p x) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e.symm) x
  exact (hl n V U p _).trans (congrArg (fun y => gen(S,N'.obj n,U,y)) q)

end HodgeAtoms.Stack
