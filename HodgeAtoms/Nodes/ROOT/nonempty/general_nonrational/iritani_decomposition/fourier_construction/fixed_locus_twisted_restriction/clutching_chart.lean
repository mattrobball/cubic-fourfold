module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_ambient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_presentation_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_cover_square
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal prestable curve of the theory `T`, over the complex numbers. -/
local notation "curves(" T ")" => (StackOver.mk (PrestableTheory.C T)
  (Pseudofunctor.StrongTrans.vcomp (PrestableTheory.q T) (StableMapRelativePOTData.b (PrestableTheory.theory T))) :
    StackOver (Spec (.of ℂ)))
/-- The curve over the stable maps, over the complex numbers. -/
local notation "curve(" U "," X ")" => (StackOver.mk (StableMapMarkedCotangentPresentation.U U)
  (Pseudofunctor.StrongTrans.vcomp (StableMapMarkedCotangentPresentation.π U) (StackOver.toBase X)) :
    StackOver (Spec (.of ℂ)))
/-- The node of the curves glued over `D`, as a map to the universal prestable curve. -/
local notation "node(" N "," γ "," T ")" => Pseudofunctor.StrongTrans.vcomp
  (Pseudofunctor.StrongTrans.vcomp (OneNodeFamily.s N) (OneNodeFamily.l N))
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left γ) (PrestableTheory.q T))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

/-- A smooth change of the prestable base identifies clutching, up to
étale localization, with projection of the nodal locus of a smoothing
ambient. The lift of the node is identified with the specified gluing section. -/
theorem bigJFixed_ordered_cartesian
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    {b : ℤ} (hD : SmoothAlgebraicStackOfDimension D b) (hb : b + 2 = (k : ℤ) - 2)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (gl : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H)
    {hM : IsDeligneMumford M(Y,k,β).X} (U : StableMapMarkedCotangentPresentation Y k β hM)
    (π : StackOver.Hom curve(U,M(Y,k,β)) M(Y,k,β)) (hπ : π.left = U.π) :
    ∃ (A : GWSmoothingAmbient π) (h₀ : StackOver.Hom A.base T.base)
      (P : StackInGroupoids.{0}) (n : StackInGroupoids.Hom P A.nodes.X)
      (p : StackInGroupoids.Hom P D.X),
      IsRepresentableWith (HoldsViaSome @Smooth) h₀.left ∧
      IsRepresentableWith (HoldsViaSome @Etale) n ∧
      ∃ (κ : StackOver.Hom curve(U,M(Y,k,β)) curves(T)) (h : StackOver.Hom A.total curves(T)),
        IsTwoCartesian U.π κ.left T.p T.q ∧
        IsTwoCartesian h.left A.family.left T.q h₀.left ∧
        Nonempty (Cell(U.U, T.C; A.toTotal.left.vcomp h.left, κ.left)) ∧
        let v := n.vcomp A.inc.left
        let u := node(N,γ,T)
        ∃ (x : Cell(P, T.C; p.vcomp u,v.vcomp h.left))
          (y : Cell(A.total.X, T.B; h.left.vcomp T.q,A.family.left.vcomp h₀.left)),
          IsTwoCartesianWithCell u h.left p v x ∧
          IsTwoCartesianWithCell T.q h₀.left h.left A.family.left y ∧
          Nonempty (Cell(D.X,T.B;u.vcomp T.q,γ.left)) ∧
          ∀ c : Cell(D.X,T.B;u.vcomp T.q,γ.left),
          ∃ d : Cell(P,T.B;p.vcomp γ.left,(v.vcomp A.family.left).vcomp h₀.left),
            IsTwoCartesianWithCell γ.left h₀.left p (v.vcomp A.family.left) d ∧
            ∀ V z, cellAt d.hom V z = cellAt c.inv V ((p.app V).toFunctor.obj z) ≫
              (T.q.app V).toFunctor.map (cellAt x.hom V z) ≫
              cellAt y.hom V ((v.app V).toFunctor.obj z) := by
  let := degreeStableMapProperty_isClosed Y k β
  obtain ⟨V, _⟩ := exists_presentation_sections_iff U
  obtain ⟨l, o, _, hκ, _⟩ := nodePresentationCartesian μ U V
  let r : U.U.toSchPseudofunctor ⟶ T.C.toSchPseudofunctor :=
    l.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} T.p T.q)
  obtain ⟨hbase⟩ := T.theory.valid.2.2.1
  let h : r ≫ T.q ≅ U.π ≫ T.p :=
    Bicategory.associator (B := SchPseudofunctor.{0}) l (TauCeti.Stack.twoFiberProduct.snd.{1,0} T.p T.q) T.q ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l (twoFibreProductComm T.p T.q).symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) l (pulledCurves T.p T.q) T.p).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) o.symm T.p
  let b : r ≫ (T.q ≫ T.theory.b) ≅ U.π ≫ M(Y,k,β).toBase :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) r T.q T.theory.b).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h T.theory.b ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) U.π T.p T.theory.b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) U.π hbase
  let κ : StackOver.Hom curve(U,M(Y,k,β)) curves(T) :=
    Over.homMk r (hom_schemeStack_eq_of_iso (X := U.U) b)
  obtain ⟨A, h, h₀, s, m, hs, hn, hl, hp, sq, sm, sm₀, _, _, tot⟩ :=
    μ.exists_smoothingAmbient U π hπ κ hκ
  obtain ⟨n, het, ⟨inc⟩⟩ := exists_nodalLocus_etale μ μ₁ μ₂ hD.1 cart H N gl
    A h h₀ sq sm₀ sm hD hb hs hn hl hp
  let {X Y : SchPseudofunctor.{0}} : Category (Pseudofunctor.StrongTrans X Y) := Bicategory.homCategory X Y
  let u : StackInGroupoids.Hom D.X T.C := node(N,γ,T)
  let p := TauCeti.Stack.twoFiberProduct.snd.{1,0} h.left u
  have car := isTwoCartesian_swap (isTwoCartesian_snd_fst h.left u)
  let z := N.s.vcomp N.l
  have hz : z.vcomp (pulledCurves γ.left T.q) ≅ 𝟙 D.X.toSchPseudofunctor :=
    Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) N.s N.overL.symm ≪≫ N.sectionL.symm
  have c : u.vcomp T.q ≅ γ.left :=
    Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z (twoFibreProductComm γ.left T.q).symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hz γ.left ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) _
  have hc := isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot inc.symm (Iso.refl u) car)
  obtain ⟨x,hx⟩ := exists_twoCartesianCell hc
  obtain ⟨y,hy⟩ := exists_twoCartesianCell sq
  refine ⟨A,h₀,_,n,p,sm₀,het,κ,h,hκ,sq,tot,x,y,hx,hy,⟨c⟩,?_⟩
  intro c₀
  let v := n.vcomp A.inc.left
  let d : p ≫ γ.left ≅ (v ≫ A.family.left) ≫ h₀.left :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p c₀.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) p u T.q).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) x T.q ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) v h.left T.q ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) v y ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) v A.family.left h₀.left).symm
  have hd : ∀ V z, cellAt d.hom V z = cellAt c₀.inv V ((p.app V).toFunctor.obj z) ≫
      (T.q.app V).toFunctor.map (cellAt x.hom V z) ≫
        cellAt y.hom V ((v.app V).toFunctor.obj z) := by
    intro V z
    simp [d,cellAt]
    erw [Category.id_comp,Category.id_comp]
  exact ⟨d,isTwoCartesianWithCell_paste hx hy c₀.symm d hd,hd⟩

/-- A smooth change of the prestable base identifies clutching, up to
étale localization, with projection of the nodal locus of a smoothing
ambient. The lift of the node is identified with the specified gluing section. -/
theorem bigJFixed_ordered_chart
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    {b : ℤ} (hD : SmoothAlgebraicStackOfDimension D b) (hb : b + 2 = (k : ℤ) - 2)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (gl : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H)
    {hM : IsDeligneMumford M(Y,k,β).X} (U : StableMapMarkedCotangentPresentation Y k β hM)
    (π : StackOver.Hom curve(U,M(Y,k,β)) M(Y,k,β)) (hπ : π.left = U.π) :
    ∃ (A : GWSmoothingAmbient π) (h₀ : StackOver.Hom A.base T.base)
      (P : StackInGroupoids.{0}) (n : StackInGroupoids.Hom P A.nodes.X)
      (p : StackInGroupoids.Hom P D.X),
      IsRepresentableWith (HoldsViaSome @Smooth) h₀.left ∧
      IsRepresentableWith (HoldsViaSome @Etale) n ∧
      IsTwoCartesian ((n.vcomp A.inc.left).vcomp A.family.left) p h₀.left γ.left ∧
      ∃ (κ : StackOver.Hom curve(U,M(Y,k,β)) curves(T)) (h : StackOver.Hom A.total curves(T)),
        IsTwoCartesian U.π κ.left T.p T.q ∧
        IsTwoCartesian h.left A.family.left T.q h₀.left ∧
        Nonempty (Cell(U.U, T.C; A.toTotal.left.vcomp h.left, κ.left)) ∧
        Nonempty (Cell(P, T.C; (n.vcomp A.inc.left).vcomp h.left, p.vcomp node(N,γ,T))) := by
  obtain ⟨A,h₀,P,n,p,sm₀,het,κ,h,hκ,sq,tot,x,y,hx,hy,⟨c⟩,hc⟩ :=
    bigJFixed_ordered_cartesian μ μ₁ μ₂ hD hb cart H N gl U π hπ
  obtain ⟨d,hd,_⟩ := hc c
  exact ⟨A,h₀,P,n,p,sm₀,het,isTwoCartesian_swap (isTwoCartesian_of_withCell hd),
    κ,h,hκ,sq,tot,⟨x.symm⟩⟩

/-- A smooth change of the prestable base identifies clutching, up to
étale localization, with projection of the nodal locus of a smoothing
ambient. This works before restricting to the fixed matching family. -/
theorem bigJFixed_clutching_chart
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    {b : ℤ} (hD : SmoothAlgebraicStackOfDimension D b) (hb : b + 2 = (k : ℤ) - 2)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (gl : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H)
    {hM : IsDeligneMumford M(Y,k,β).X} (U : StableMapMarkedCotangentPresentation Y k β hM)
    (π : StackOver.Hom curve(U,M(Y,k,β)) M(Y,k,β)) (hπ : π.left = U.π) :
    ∃ (A : GWSmoothingAmbient π) (h₀ : StackOver.Hom A.base T.base)
      (P : StackInGroupoids.{0}) (n : StackInGroupoids.Hom P A.nodes.X)
      (p : StackInGroupoids.Hom P D.X),
      IsRepresentableWith (HoldsViaSome @Smooth) h₀.left ∧
      IsRepresentableWith (HoldsViaSome @Etale) n ∧
      IsTwoCartesian ((n.vcomp A.inc.left).vcomp A.family.left) p h₀.left γ.left ∧
      ∃ (κ : StackOver.Hom curve(U,M(Y,k,β)) curves(T)) (h : StackOver.Hom A.total curves(T)),
        IsTwoCartesian U.π κ.left T.p T.q ∧
        IsTwoCartesian h.left A.family.left T.q h₀.left ∧
        Nonempty (Cell(U.U, T.C; A.toTotal.left.vcomp h.left, κ.left)) := by
  obtain ⟨A,b,P,n,p,s,t,r,κ,h,j,k,l,_⟩ :=
    bigJFixed_ordered_chart μ μ₁ μ₂ hD hb cart H N gl U π hπ
  exact ⟨A,b,P,n,p,s,t,r,κ,h,j,k,l⟩

end HodgeAtoms.Stack
