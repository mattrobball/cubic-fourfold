module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotan_factor
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

/-- The cotangent projection maps on a finite scheme power form a coproduct.
This universal property persists after any additive functor. -/
theorem bigJFixed_cotan_power (Y : Over SC) [Smooth Y.hom]
    (P : RelativeDmCotangentPresentation (sm Y.hom))
    {C : Type*} [Category* C] [Preadditive C] (n : ℕ) :
    let Z := schemePower Y n
    ∀ (L : RelativeDmCotangentPresentation (sm Z.hom))
      (ep : ∀ i : Fin n, (sm pr(Y,n,i) ≫ sm Y.hom : rep Z.left ⟶ rep SC) ≅ sm Z.hom ≫ 𝟙 (rep SC))
      (F : DerivedCategory (DifferentialStackModules (schemeStack Z.left)) ⥤ C) [F.Additive]
      (G : C),
    let u := fun i => F.map (RelativeDmCotangentDescent (dm Y.left) (dm Z.left) bas bas
      (sm Y.hom) (sm Z.hom) (sm pr(Y,n,i)) (𝟙 _) (ep i) P L).val
    ∀ a : ∀ i, F.obj ((dmStackDerivedPullback (sm pr(Y,n,i)) (dm Y.left) (dm Z.left)).obj
        (P.cotangentObject (dm Y.left) bas)) ⟶ G,
      ∃! w : F.obj (L.cotangentObject (dm Z.left) bas) ⟶ G, ∀ i, u i ≫ w = a i := by
  induction n with
  | zero =>
    intro Z L ep F _ G u a
    exact ⟨0,fun i => i.elim0,fun v _ => (F.map_isZero (bigJFixed_cotan_origin Y L)).eq_of_src v 0⟩
  | succ n ih =>
    intro Z L ep F _ G u a
    let T := schemePower Y n
    have hT : Smooth T.hom := bigJFixed_power_smooth Y n
    have hZ : Smooth Z.hom := bigJFixed_power_smooth Y (n+1)
    obtain ⟨p,hp,he⟩ := bigJFixed_power_split Y n
    obtain ⟨Q,_⟩ := exists_smoothCotangent T.hom bas
    obtain ⟨e⟩ := bigJFixed_cotan_cell p.left T.hom Z.hom (Over.w p)
    let et := fun i : Fin n => (bigJFixed_cotan_cell pr(Y,n,i) Y.hom T.hom
      (WidePullback.π_arrow _ _)).some
    have hb := bigJFixed_cotan_binary p.left pr(Y,n+1,0) T.hom Y.hom Z.hom (Over.w p)
      (WidePullback.π_arrow _ _) hp e (ep 0) Q P L
    let H := dmStackDerivedPullback (sm p.left) (dm T.left) (dm Z.left)
    have : H.Additive := dmStackDerivedPullback_additive (sm p.left) (dm T.left) (dm Z.left)
    let d := (RelativeDmCotangentDescent (dm T.left) (dm Z.left) bas bas
      (sm T.hom) (sm Z.hom) (sm p.left) (𝟙 _) e Q L).val
    let g := fun i => F.map (H.map (RelativeDmCotangentDescent (dm Y.left) (dm T.left) bas bas
      (sm Y.hom) (sm T.hom) (sm pr(Y,n,i)) (𝟙 _) (et i) P Q).val)
    refine bigJFixed_cotan_step u (F.map d) g ?_ G a (ih Q et (H ⋙ F) G) ?_
    · intro i
      exact bigJFixed_cotan_factor _ _ _ (he i) (et i) e (ep i.succ) P Q L F
    · intro v
      exact bigJFixed_cotan_sum _ _ hb F v (a 0)

end HodgeAtoms
