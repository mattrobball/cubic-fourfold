module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pair_product
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pair_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_presentation

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.class_model
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pair_presentation.api

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory
open HodgeAtoms.Stack
namespace HodgeAtoms
universe w
open TauCeti.AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false


/-- Two linearizations on the same stack give a linearization of simultaneous frames for the product group. -/
theorem frameLinearizationPair {S : Scheme.{0}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {T : Grp (Over S)} {act : StrictSliceGroupAction T F}
    {G H : Over S} [GrpObj G] [GrpObj H]
    {A B : FrameTransportSystem.{0,w} F} {X : FrameBasisAction A G} {Y : FrameBasisAction B H}
    {L : FrameTotalTransport A X} {N : FrameTotalTransport B Y}
    (V : FrameTotalLinearization L act) (W : FrameTotalLinearization N act) :
    ∃ R : FrameTotalTransport (A.pair B) (FrameBasisAction.pair A B X Y),
      Nonempty (FrameTotalLinearization R act) := by
  let R : FrameTotalTransport (A.pair B) (FrameBasisAction.pair A B X Y) := {
    res := fun f v => (L.res f v.1, N.res f v.2)
    spec := fun f v => Prod.ext (L.spec f v.1) (N.spec f v.2)
    id := fun v => Prod.ext (L.id v.1) (N.id v.2)
    comp := fun f g v => Prod.ext (L.comp f g v.1) (N.comp f g v.2)
    act := by
      intro x y f g v
      apply Prod.ext
      · exact (L.act f (g ≫ fst G H) v.1).trans
          (congrArg (fun k => X.act k (L.res f v.1)) (Category.assoc f.base g (fst G H)).symm)
      · exact (N.act f (g ≫ snd G H) v.2).trans
          (congrArg (fun k => Y.act k (N.res f v.2)) (Category.assoc f.base g (snd G H)).symm) }
  have mk {I J K Z : Type w} {i : I} {j : J} {k : K} {z : Z}
      (h : HEq i k) (e : HEq j z) : HEq (i,j) (k,z) := by
    cases h
    cases e
    rfl
  exact ⟨R, ⟨{
    move := fun x g v => (V.move x g v.1, W.move x g v.2)
    natural := fun f _ _ e v => Prod.ext (V.natural f e v.1) (W.natural f e v.2)
    basis := fun x g k v => Prod.ext (V.basis x g (k ≫ fst G H) v.1) (W.basis x g (k ≫ snd G H) v.2)
    unit := fun x v => mk (V.unit x v.1) (W.unit x v.2)
    mul := fun x g h v => mk (V.mul x g h v.1) (W.mul x g h v.2) }⟩⟩

/-- A quasi-affine scheme representing simultaneous frames of two locally trivial linearized systems yields a smooth affine atlas with equivariant classifying map. -/
theorem frameAtlasFromPair {S0 : Scheme.{0}} {P U G H : Over S0} [GrpObj G] [GrpObj H]
    [IsAffineHom (G ⊗ H).hom] [Smooth (G ⊗ H).hom] (F : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hG : ∀ T : (Over S0)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    [hs : F.IsStack (Scheme.fppfTopology.over S0)]
    {T : Grp (Over S0)} (act : StrictSliceGroupAction T F)
    (a : DmStackGroupAction (G := T.X) (StackOver.ofSlice F hG hs).X (StackOver.ofSlice F hG hs).toBase)
    (eq : a.smul = sliceExtensionActionMorphism hG hs act) (hu : U.left.IsQuasiAffine)
    (A B : FrameTransportSystem.{0,w} F) (X : FrameBasisAction A G) (Y : FrameBasisAction B H)
    {L : FrameTotalTransport A X} {N : FrameTotalTransport B Y}
    (V : FrameTotalLinearization L act) (W : FrameTotalLinearization N act)
    (b : U ⟶ P) (x : F.obj ⟨op P⟩) (φ : A.Fr P x)
    (ψ : B.Fr U ((F.map b.op.toLoc).toFunctor.obj x))
    (first : ∀ T Y (α : A.Fr T Y), ∃! p : T ⟶ P,
      ∃ f : (F.map p.op.toLoc).toFunctor.obj x ⟶ Y, A.push f (A.pull p φ) = α)
    (rigid : ∀ T Y (p : T ⟶ P) (f g : (F.map p.op.toLoc).toFunctor.obj x ⟶ Y),
      A.push f (A.pull p φ) = A.push g (A.pull p φ) → f = g)
    (second : ∀ T (p : T ⟶ P) (β : B.Fr T ((F.map p.op.toLoc).toFunctor.obj x)),
      ∃! l : T ⟶ U, ∃ h : l ≫ b = p,
        B.push ((F.mapComp' b.op.toLoc l.op.toLoc p.op.toLoc (by subst h; rfl)).inv.toNatTrans.app x)
          (B.pull l ψ) = β)
    (ha : ∀ (T : Over S0) (ξ : F.obj ⟨op T⟩) (t : T.left), ∃ V : T.left.Opens, t ∈ V ∧
      Nonempty (A.Fr (Over.mk (V.ι ≫ T.hom))
        ((F.map (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj ξ)))
    (hb : ∀ (T : Over S0) (ξ : F.obj ⟨op T⟩) (t : T.left), ∃ V : T.left.Opens, t ∈ V ∧
      Nonempty (B.Fr (Over.mk (V.ι ≫ T.hom))
        ((F.map (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj ξ))) :
    let M := StackOver.ofSlice F hG hs
    ∃ p : SmoothAtlas M.X.toSchPseudofunctor, p.U.IsQuasiAffine ∧
      IsRepresentableWith affineOverTest p.map ∧
      Nonempty (EquivariantFrameClassifyingMap (M := M) a p) := by
  obtain ⟨R,⟨W'⟩⟩ := frameLinearizationPair V W
  obtain ⟨action,Θ,_,ht⟩ := framePairPresentation F hG A B X Y b x φ ψ first rigid second ha hb
  let _ := action
  let K : Grp (Over S0) := ⟨G ⊗ H⟩
  let q (z : F.CoGrothendieck) : QuotientStackObj (G ⊗ H) U z.base :=
    (Θ.app ⟨op z.base⟩).toFunctor.obj z.fiber
  let Q (z : F.CoGrothendieck) : QuotientStackObj K.X (Over.mk (𝟙 S0)) z.base := {
    E := (q z).E
    π := (q z).π
    act := (q z).act
    isTorsor := (q z).isTorsor
    eps := Over.homMk (q z).E.hom (Category.comp_id _)
    isEquivariant := ⟨Over.mkIdTerminal.hom_ext _ _⟩ }
  choose τ hτ using ht
  let υ (z : F.CoGrothendieck) : (A.pair B).Fr (Q z).E
      ((F.map (Q z).π.op.toLoc).toFunctor.obj z.fiber) := τ z.base z.fiber
  have coord (z : F.CoGrothendieck) := frameTotalCoordinateExists R hG z (Q z).π (υ z)
    ((hτ z.base).1 z.fiber) ((hτ z.base).2.1 z.fiber)
  exact frameAtlasFromCoordinates hG hs act a eq K W' ⟨U,(F.map b.op.toLoc).toFunctor.obj x⟩
    (A.pull b φ,ψ) hu (framePairUniversal A B b φ ψ (fun T => hG (op T)) first rigid second)
    (framePairRigid A B b φ ψ rigid) Q υ (fun z => Classical.choice (coord z))

end HodgeAtoms
